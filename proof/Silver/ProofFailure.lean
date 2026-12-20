module

public import Silver.DiagnosticsSource
public import Silver.ProtectedToolRoute
public meta import Silver.ProtectedToolLiterals
public meta import Silver.CertificateWitness

@[expose] public section
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.ProofFailure

/-- The caller owns the exit state. Describe has only input parameters.
GNATprove checks the implementation against these global effects. -/
inductive Effect | files | bytes | count | ended | closed | exitState
  deriving DecidableEq

def Effect.name : Effect → List Char
  | .files => driver_chars% "Ada.Text_IO.File_System"
  | .bytes => driver_chars% "Silver_Platform.Read_Bytes"
  | .count => driver_chars% "Silver_Platform.Read_Count"
  | .ended => driver_chars% "Silver_Platform.Read_Ended"
  | .closed => driver_chars% "Silver_Platform.Read_Closed"
  | .exitState => driver_chars% "Silver_Runtime.Exit_State"

def lineEffect := Effect.files

def effects : List (List Effect) := [[.files, .bytes], [.count, .ended], [.closed]]

def diagnosticSource : List Char :=
  driver_chars% r###"with Ada.Text_IO;
with Interfaces.C;
with Silver_Application_Report_Metadata;
with Silver_Application_Units;
with Silver_Libraries;
with Silver_Platform;

--  Best-effort notices. A failed write must not select the exit status.
package Silver_Diagnostics with SPARK_Mode => On is
   procedure Line (Text : String)
     with Global => (In_Out => "### ++ lineEffect.name ++ driver_chars% r###");

   --  Failure-only observations. No result can authorize a build, and the
   --  caller has already set the exit status. Keep all workspace files intact.
   procedure Describe
     (Directory : Silver_Platform.Workspace_Path; Status, Error_Number : Interfaces.C.int;
      Proof_Command, Main_Source, Project_Text, Package_Stem, Configuration_Text : String;
      Sources : Silver_Application_Units.Bundle;
      Library_Sources : Silver_Libraries.Source_Set;
      Output_Mode, Input_Mode, Package_Mode, Protected_Mode : Boolean)
     with Global => (In_Out => ("### ++
  List.intercalate (driver_chars% ",\n                                ")
    (effects.map fun row => List.intercalate (driver_chars% ", ") (row.map Effect.name)) ++
  driver_chars% r###")),
          Pre => Package_Stem'Length <= Silver_Application_Report_Metadata.Max_Package_Stem_Length
            and then (if Package_Mode then Silver_Application_Units.Valid (Sources));
end Silver_Diagnostics;
"###

set_option maxRecDepth 5000 in
theorem diagnostic_exact : Source.diagnostics = String.ofList diagnosticSource := by
  kernel_exact (Eq.refl Source.diagnostics)

theorem preserves_status : lineEffect ≠ .exitState ∧ Effect.exitState ∉ effects.flatten := by decide

/-- These two status codes are single decimal digits in the Ada source. -/
def digit (code : Fin 10) : Char := Char.ofNat ('0'.toNat + code.val)

theorem digit_value (c : Fin 10) : (digit c).toNat = '0'.toNat + c.val := by
  revert c
  decide

/-- Prove's Static postcondition supplies the original command and the
equivalence of Success to this comparison, including unsuccessful calls. -/
def successCode : Fin 10 := 0

def comparison : List Char :=
  driver_chars% "Interfaces.C.\"=\" (Command_Status, " ++ [digit successCode, ')']

inductive Guard | success | failure

def Guard.eval (succeeded : Bool) : Guard → Bool
  | .success => succeeded
  | .failure => !succeeded

def Guard.render : Guard → List Char
  | .success => driver_chars% "Success"
  | .failure => driver_chars% "not Success"

inductive Instruction
  | status (code : Fin 10)
  | describe
  | stop

def Instruction.render : Instruction → List Char
  | .status code =>
    driver_chars% "            Silver_Runtime.Set_Exit_Status (" ++ [digit code] ++
      driver_chars% ");\n"
  | .describe => driver_chars% r###"            Silver_Diagnostics.Describe
              (Directory, Command_Status, Command_Errno, Proof_Command, Main_Source, Project_Text,
               Package_Stem, Configuration_Text, Sources, Library_Sources, Output_Mode,
               Input_Mode, Package_Mode, Protected_Mode);
"###
  | .stop => driver_chars% "            return;\n"

structure Branch where
  condition : Guard
  body : List Instruction

def branch : Branch := ⟨.failure, [.status 3, .describe, .stop]⟩

def Branch.render (b : Branch) : List Char :=
  driver_chars% "         Prove;\n         if " ++ b.condition.render ++ driver_chars% " then\n" ++
    b.body.flatMap Instruction.render ++ driver_chars% "         end if;\n"

/-- Project calls to the compiled driver stages, the failure path and the
optional launch within Publish. A diagnostic call may fail to return. The
status event records the assignment before the call, without assuming
normal process termination or delivery of the diagnostic output. -/
inductive Event
  | stage (s : Stage)
  | status (code : Nat)
  | describe (status errno : Int) (command : String)
  | launch

def execute (status errno : Int) (command : String) (returns : Bool) (next : List Event) :
    List Instruction → List Event
  | [] => next
  | .status code :: rest => .status code.val :: execute status errno command returns next rest
  | .describe :: rest =>
    .describe status errno command :: (if returns then execute status errno command returns next rest else [])
  | .stop :: _ => []

def Branch.run (b : Branch) (status errno : Int) (command : String) (returns : Bool) (next : List Event) :=
  if b.condition.eval (decide (status = (successCode.val : Int))) then
    execute status errno command returns next b.body
  else next

/-- A zero outer status hands control to the continuation unchanged. In
Compile this continuation still contains the report and identity guards. -/
theorem passed (errno : Int) (command : String) (returns : Bool) (next : List Event) :
    branch.run 0 errno command returns next = next := rfl

theorem failed {status : Int} (bad : status ≠ 0) (errno : Int) (command : String)
    (returns : Bool) (next : List Event) :
    branch.run status errno command returns next = [.status 3, .describe status errno command] := by
  cases returns <;> simp [branch, Branch.run, Guard.eval, successCode, bad, execute] <;> rfl

/-- Visit the same blocks used by driverWith. For every other block,
advance covers arbitrary results of its checks, including a skipped
conditional block. Only Publish contains a call to Run_Application. -/
def trace (atProof : List Event → List Event) (advance : Stage → Bool) (runAfter : Bool) :
    List Stage → List Event
  | [] => []
  | stage :: rest =>
    let next := trace atProof advance runAfter rest
    .stage stage :: match stage with
      | .prove => atProof next
      | .publish => if runAfter then [.launch] else []
      | s => if advance s then next else []

theorem success_unchanged (errno : Int) (command : String) (returns : Bool)
    (advance : Stage → Bool) (runAfter : Bool) :
    trace (branch.run 0 errno command returns) advance runAfter stages =
      trace id advance runAfter stages := by
  rw [show branch.run 0 errno command returns = id from funext (passed errno command returns)]

/-- This covers every earlier failure as well as entry into Prove. No
answer to any other check, diagnostic outcome or run flag can get past
a nonzero proof result. -/
theorem no_artifact {status : Int} (bad : status ≠ 0) (errno : Int) (command : String) (returns : Bool)
    (advance : Stage → Bool) (runAfter : Bool) :
    let events := trace (branch.run status errno command returns) advance runAfter stages
    .stage .build ∉ events ∧ .stage .publish ∉ events ∧ .launch ∉ events := by
  cases a : advance .packageFiles <;> cases b : advance .mainFile <;>
    cases c : advance .capture <;> cases d : advance .project <;>
    simp [stages, trace, failed bad, a, b, c, d]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.ProofFailure
