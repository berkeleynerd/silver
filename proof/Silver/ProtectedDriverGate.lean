module

public import Silver.ProtectedAliProducer

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

/-! The protected part of Compile, between Read_Package_Proof and the
library report check. Assess receives its evaluated actual parameters.
The independent policy of Read_Proof remains parametric, so the early
returns also cover failed and overlong reads. -/
namespace Gate

/-- For an accepted package Compile receives the packed source and
Analysis. The local declarations select the package arms below. In
particular the owner's uses differ from the unit-wide use summary. -/
inductive Operand : Type → Type
  | source : Operand ApplicationUnits.Bundle
  | info : Operand PackageBindings.Metadata
  | functions : Operand FunctionBindings.Metadata
  | procedures : Operand ProcedureBindings.Metadata
  | ownUses : Operand Names.OperationSet
  | directUses : Operand Names.OperationSet

def Operand.eval (unit : Job) : Operand α → α
  | .source => unit.sources
  | .info => unit.analysis.packageInfo
  | .functions => unit.analysis.mainFunctions
  | .procedures => unit.analysis.mainProcedures
  | .ownUses => unit.analysis.mainOwnDirectUses
  | .directUses => unit.analysis.mainDirectUses

def Operand.expression : Operand α → List Char
  | .source => driver_chars% "Sources.Pool (1 .. Sources.Used)"
  | .info => driver_chars% "Analysis.Package_Info"
  | .functions => driver_chars% "Analysis.Main_Functions"
  | .procedures => driver_chars% "Analysis.Main_Procedures"
  | .ownUses => driver_chars% "Analysis.Main_Own_Direct_Uses"
  | .directUses => driver_chars% "Analysis.Main_Direct_Uses"

def Operand.name : Operand α → List Char
  | .source => driver_chars% "Source"
  | .functions => driver_chars% "Functions"
  | .procedures => driver_chars% "Procedures"
  | .ownUses => driver_chars% "Main_Own_Uses"
  | op => op.expression

def Operand.declaration (op : Operand α) (kind interactive fallback : List Char) : List Char :=
  op.name ++ driver_chars% " : constant " ++ kind ++
  driver_chars% " :=\n           (if Package_Mode then " ++ op.expression ++
  driver_chars% "\n            elsif Input_Mode then " ++ interactive ++
  driver_chars% "\n            else " ++ fallback ++ driver_chars% ");"

inductive ContextSlot | main

def ContextSlot.name : ContextSlot → List Char
  | .main => driver_chars% "Main_Context"

def ContextSlot.field (slot : ContextSlot) := slot.name ++ driver_chars% ".Ceiling"

structure AssessCall where
  folder : String
  source : Operand ApplicationUnits.Bundle
  info : Operand PackageBindings.Metadata
  functions : Operand FunctionBindings.Metadata
  procedures : Operand ProcedureBindings.Metadata
  uses : Operand Names.OperationSet
  result : ContextSlot

def assessCall : AssessCall :=
  ⟨"obj/gnatprove", .source, .info, .functions, .procedures, .ownUses, .main⟩

/-- File keys in the proof directory are workspace-relative. The stem is
the same Package_Stem field used by the naming and project expressions. -/
def directory := assessCall.folder
def mainFile := directory ++ "/main~1.spark"

def AssessCall.inputs (call : AssessCall) (unit : Job) : Job :=
  {unit with
    sources := call.source.eval unit
    analysis := {unit.analysis with
      packageInfo := call.info.eval unit
      mainFunctions := call.functions.eval unit
      mainProcedures := call.procedures.eval unit
      mainOwnDirectUses := call.uses.eval unit}}

theorem assessCall_inputs (unit : Job) : assessCall.inputs unit = unit := rfl

/-- Compile computes this local before the call. Its evaluated value
selects the ALI stem even when the full package name needs an alias. -/
def stemArgument : Field := .packageStem

theorem assessCall_stem (host : Host) (unit : Job) :
    let locals : Locals := ⟨host, packageName unit.sources unit.analysis.packageInfo, mode unit.analysis⟩
    (stemArgument.eval locals).toList = Ali.stem (assessCall.inputs unit) := rfl

def AssessCall.render (call : AssessCall) : List Char :=
  driver_chars% "Silver_Protected_Report_Evidence.Assess\n              (Report_Directory => Directory & " ++
  quoted ('/' :: call.folder.toList) ++ driver_chars% ", Package_Stem => " ++ stemArgument.spelling ++
  driver_chars% ",\n               Source => " ++ call.source.name ++ driver_chars% ", Info => " ++ call.info.name ++
  driver_chars% ",\n               Main_Functions => " ++ call.functions.name ++
  driver_chars% ", Main_Procedures => " ++ call.procedures.name ++
  driver_chars% ",\n               Main_Own_Direct_Uses => " ++ call.uses.name ++
  driver_chars% ", Result => " ++ call.result.field ++ driver_chars% ");\n"

/-- The ceiling projection of For_Main and of the unchanged field in
Compile's delta aggregate. The value is overwritten only by Assess. -/
def status : Option Bool → List Char
  | none => driver_chars% "Unresolved"
  | some false => driver_chars% "Not_Required"
  | some true => driver_chars% "Required"

inductive Scope | main | packageUnit
  deriving DecidableEq

def Scope.name : Scope → List Char
  | .main => driver_chars% "Main_Report"
  | .packageUnit => driver_chars% "Package_Report"

structure InitialCeiling where
  scope : Scope
  present : Option Bool
  absent : Option Bool

def initial : InitialCeiling := ⟨.main, none, some false⟩
def forMain : Scope := .main

def InitialCeiling.eval (init : InitialCeiling) (scope : Scope) (info : PackageBindings.Metadata) : Option Bool :=
  if scope = init.scope ∧ info.protectedObject ≠ {} then init.present else init.absent

theorem initial_main (info : PackageBindings.Metadata) :
    initial.eval forMain info = if info.protectedObject = {} then some false else none := by
  simp [InitialCeiling.eval, initial, forMain]

def InitialCeiling.render (init : InitialCeiling) : List Char :=
  driver_chars% "(if Scope = " ++ init.scope.name ++
  driver_chars% " and then Info.Protected_Object /= Packages.No_Name then\n                    " ++
  status init.present ++ driver_chars% " else " ++ status init.absent ++ [')']

structure Flags where
  read : Bool
  tooLong : Bool
  complete : Bool

structure Frame where
  ceiling : Option Bool
  inspected : Option (Option Bool) := none
  flags : Flags := ⟨false, false, false⟩

def ContextSlot.load (s : Frame) : ContextSlot → Option Bool
  | .main => s.ceiling

def ContextSlot.store (s : Frame) (v : Option Bool) : ContextSlot → Frame
  | .main => {s with ceiling := v}

inductive Flag | read | tooLong | complete

def Flag.name : Flag → List Char
  | .read => driver_chars% "Report_Read"
  | .tooLong => driver_chars% "Report_Too_Long"
  | .complete => driver_chars% "Report_Complete"

def Flag.load (s : Frame) : Flag → Bool
  | .read => s.flags.read
  | .tooLong => s.flags.tooLong
  | .complete => s.flags.complete

def Flag.store (s : Frame) (v : Bool) : Flag → Frame
  | .read => {s with flags.read := v}
  | .tooLong => {s with flags.tooLong := v}
  | .complete => {s with flags.complete := v}

inductive Condition
  | equals (slot : ContextSlot) (value : Option Bool)
  | get (flag : Flag)
  | neg (flag : Flag)
  | both (left right : Condition)
  | either (left right : Condition)

def Condition.eval (s : Frame) : Condition → Bool
  | .equals slot v => slot.load s == v
  | .get flag => flag.load s
  | .neg flag => !flag.load s
  | .both l r => l.eval s && r.eval s
  | .either l r => l.eval s || r.eval s

def Condition.render : Condition → List Char
  | .equals slot v => slot.field ++ driver_chars% " = Package_Reports." ++ status v
  | .get flag => flag.name
  | .neg flag => driver_chars% "not " ++ flag.name
  | .both l r => l.render ++ driver_chars% " and then " ++ r.render
  | .either l r => l.render ++ driver_chars% " or else " ++ r.render

/-- Executable assignments in the output arm of Read_Proof. The ghost
audit and the executable policy both receive the same context. -/
inductive Value
  | constant (v : Bool)
  | policy (context : ContextSlot)

def Value.render : Value → List Char
  | .constant v => if v then driver_chars% "True" else driver_chars% "False"
  | .policy slot =>
    driver_chars% r###"(if Output_Mode then
                 Silver_Library_Reports.Complete_Application_Proof
                   (Report (1 .. Report_Last), Application_Kind, "### ++ Operand.source.name ++
    driver_chars% ", " ++ Operand.functions.name ++ driver_chars% ", " ++ Operand.procedures.name ++
    driver_chars% ", " ++ slot.name ++
    driver_chars% ")\n                else Silver_Reports.Complete_Null_Proof (Report (1 .. Report_Last)))"

structure Assignment where
  target : Flag
  value : Value

def Assignment.render (a : Assignment) : List Char :=
  a.target.name ++ driver_chars% " := " ++ a.value.render ++ [';']

def Assignment.run (a : Assignment) (report : Option Bool → Flags) (s : Frame) : Frame :=
  match a.value with
  | .constant v => a.target.store s v
  | .policy slot =>
    let context := slot.load s
    a.target.store {s with inspected := some context} (report context).complete

structure Reader where
  tooLong : Flag
  read : Flag
  reset : Assignment
  usable : Condition
  auditContext : ContextSlot
  finish : Assignment

def reader : Reader :=
  ⟨.tooLong, .read, ⟨.complete, .constant false⟩, .both (.get .read) (.neg .tooLong),
    .main, ⟨.complete, .policy .main⟩⟩

def Reader.render (r : Reader) : List Char :=
  driver_chars% r###"if Output_Mode then
               Silver_Report_Reader.Read_Report
                 (Report_Name, Report, Report_Last, "### ++ r.tooLong.name ++ driver_chars% ", " ++ r.read.name ++
  driver_chars% r###");
            else
               --  The null recognizer has its own raw-text policy.
               Read_File (Report_Name, Report, Report_Last, Report_Too_Long, Report_Read);
            end if;
            "### ++ r.reset.render ++ driver_chars% "\n            if " ++ r.usable.render ++
  driver_chars% r###" then
               if Output_Mode then
                  Silver_Report_Projection_Audit.Application
                    (Silver_Report_Reader.Raw_Bytes, Silver_Report_Reader.Projected_Bytes,
                     Silver_Report_Reader.Report_State, Report, Report_Last, Application_Kind, "### ++
  Operand.source.name ++ driver_chars% ", " ++ Operand.functions.name ++ driver_chars% ", " ++
  Operand.procedures.name ++ driver_chars% ", " ++ r.auditContext.name ++ driver_chars% r###");
                  Raw_Application_Report := Silver_Report_Reader.Raw_Bytes;
                  Application_Report_Read_Complete :=
                    Silver_Report_Reader.Report_Ended and then Silver_Report_Reader.Report_Closed;
               end if;
               "### ++ r.finish.render ++ driver_chars% "\n            end if;"

def Reader.run (r : Reader) (report : Option Bool → Flags) (s : Frame) : Frame :=
  let f := report (r.auditContext.load s)
  let received := r.read.store (r.tooLong.store s f.tooLong) f.read
  let start := r.reset.run report received
  if r.usable.eval start then r.finish.run report start else start

/-- A failed or oversized read does not call the application policy, even
when the supplied policy would otherwise return true. -/
theorem reader_exact (report : Option Bool → Flags) (s : Frame) :
    reader.run report s =
      let f := report s.ceiling
      if f.read && !f.tooLong then
        {s with inspected := some s.ceiling, flags := f}
      else {s with flags := {f with complete := false}} := by
  simp only [reader, Reader.run, Assignment.run, ContextSlot.load, Flag.store,
    Condition.eval, Flag.load]

inductive Failure | assessment | report

def Failure.message : Failure → List Char
  | .assessment => driver_chars% "incomplete protected-call evidence."
  | .report => driver_chars% "missing or incomplete proof evidence."

inductive Statement
  | assess (call : AssessCall)
  | readProof
  | stopIf (condition : Condition) (failure : Failure)

structure Program where
  protectedBody : List Statement
  mainBody : List Statement
  readProof : Reader

def program : Program :=
  ⟨[.assess assessCall, .stopIf (.equals .main none) .assessment],
   [.readProof, .stopIf (.either (.neg .read) (.get .tooLong)) .report,
    .stopIf (.neg .complete) .report], reader⟩

def Statement.render (indent : List Char) : Statement → List Char
  | .assess call => indent ++ call.render
  | .readProof => indent ++ driver_chars% "Read_Proof;\n"
  | .stopIf guard failure =>
    indent ++ driver_chars% "if " ++ guard.render ++ driver_chars% " then\n" ++
    indent ++ driver_chars% "   Failure (\"Verification failure for admitted Silver: " ++
    failure.message ++ driver_chars% "\");\n" ++ indent ++ driver_chars% "   return;\n" ++
    indent ++ driver_chars% "end if;\n"

def Program.renderProtected (p : Program) : List Char :=
  driver_chars% "         if " ++ Test.protectedMode.spelling ++ driver_chars% " then\n" ++
    p.protectedBody.flatMap (Statement.render (driver_chars% "            ")) ++
    driver_chars% "         end if;\n"

def Program.renderMain (p : Program) : List Char :=
  p.mainBody.flatMap (Statement.render (driver_chars% "         "))

def Statement.step (p : Program) (unit : Job) (answer : Job → Option Bool) (report : Option Bool → Flags)
    (s : Frame) : Statement → Except Failure Frame
  | .assess call => .ok (call.result.store s (answer (call.inputs unit)))
  | .readProof => .ok (p.readProof.run report s)
  | .stopIf guard failure => if guard.eval s then .error failure else .ok s

def Program.execute (p : Program) (unit : Job) (answer : Job → Option Bool)
    (report : Option Bool → Flags) : Except Failure Frame :=
  let start : Frame := {ceiling := initial.eval forMain unit.analysis.packageInfo}
  let code := (if mode unit.analysis then p.protectedBody else []) ++ p.mainBody
  code.foldlM (Statement.step p unit answer report) start

private theorem protected_step {unit : Job} (selected : mode unit.analysis = true)
    (answer : Job → Option Bool) (report : Option Bool → Flags) :
    program.execute unit answer report =
      if answer unit == none then .error .assessment
      else program.mainBody.foldlM (Statement.step program unit answer report) {ceiling := answer unit} := by
  rw [Program.execute, ite_eq_left selected]
  simp only [program, List.cons_append, List.nil_append, List.foldlM_cons, Statement.step,
    assessCall_inputs, ContextSlot.store, Condition.eval, ContextSlot.load, Except.bind, bind]
  cases answer unit <;> rfl

theorem unresolved {unit : Job} {answer : Job → Option Bool} (selected : mode unit.analysis = true)
    (answered : answer unit = none) (report : Option Bool → Flags) :
    program.execute unit answer report = .error .assessment := by
  rw [protected_step selected, answered]
  rfl

private theorem main_step (unit : Job) (answer : Job → Option Bool) (report : Option Bool → Flags)
    (decision : Bool) :
    program.mainBody.foldlM (Statement.step program unit answer report) {ceiling := some decision} =
      let flags := report (some decision)
      if flags.read && !flags.tooLong && flags.complete then
        .ok ⟨some decision, some (some decision), flags⟩
      else .error .report := by
  generalize val : report (some decision) = f
  rcases f with ⟨r,t,c⟩
  cases r <;> cases t <;> cases c <;>
    simp [program, List.foldlM, Statement.step, Condition.eval, Flag.load,
      reader_exact, val, Except.bind, bind, pure, Except.pure]

theorem decided {unit : Job} {answer : Job → Option Bool}
    (selected : mode unit.analysis = true) (decision : Bool)
    (answered : answer unit = some decision) (report : Option Bool → Flags) :
    program.execute unit answer report =
      let flags := report (some decision)
      if flags.read && !flags.tooLong && flags.complete then
        .ok ⟨some decision, some (some decision), flags⟩
      else .error .report := by
  rw [protected_step selected, answered]
  exact main_step unit answer report decision

theorem ordinary {unit : Job} (selected : mode unit.analysis = false)
    (absent : unit.analysis.packageInfo.protectedObject = {}) (answer : Job → Option Bool)
    (report : Option Bool → Flags) :
    program.execute unit answer report =
      let flags := report (some false)
      if flags.read && !flags.tooLong && flags.complete then
        .ok ⟨some false, some (some false), flags⟩
      else .error .report := by
  rw [Program.execute, initial_main, ite_eq_left absent, ite_eq_right (Bool.eq_false_iff.mp selected),
    List.nil_append]
  exact main_step unit answer report false

end Gate
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
