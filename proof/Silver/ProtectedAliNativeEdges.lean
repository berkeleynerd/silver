module

public import Silver.ProtectedAliNativeCommands

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
open Driver (Job)
open Packages.ProtectedObjects.Locking

open Why (Word)
set_option maxRecDepth 4096

def resolveItem : Expr (Option Symbol) :=
  ⟨driver_chars% "Resolve (Item, Source, Unit_Name, Object_Name, Info, Main_Functions, Main_Procedures)",
   fun e _ => resolver.run e.unit e.item⟩

def readOwner : Command :=
  let owner := put (driver_chars% "State.Owner") (fun p v => {p with data.owner := v}) resolveItem
  let belongs := check ⟨driver_chars% "Is_Owner (State.Owner, Main, Info, Main_Functions, Main_Procedures)",
    fun e p => p.data.owner.any (fun s => ownerTest.run e.unit e.main (code s))⟩
  let fresh := requireAlso ⟨driver_chars% "not State.Seen_Owners (State.Owner)",
    fun _ p => p.data.owner.any (fun s => decide (s ∉ p.data.seen))⟩
  let record := update (driver_chars% "State.Seen_Owners (State.Owner)")
    (fun p => {p with data.seen := p.data.seen ++ p.data.owner.toList})
  let locked := requireAlso
    ⟨driver_chars% "State.Owner <= Info.Routine_Count\n                    and then State.Seen_Owners (State.Owner) and then not Evidence.Locks (State.Owner)",
      fun _ p => match p.data.owner with
       | some (.caller who) => decide (.caller who ∈ p.data.seen) && !p.data.bits .locks who
       | _ => false⟩
  seqLine owner 15 <| seqLine belongs 15 <|
    branch 15 (isKind .direct) (seqLine fresh 18 record) (els 15 locked)

def countBlock : Command :=
  let number : Expr (Option Nat) := ⟨driver_chars% "Number (Item, Unknown, N)", fun e _ => readCount e.item⟩
  let load : Command :=
    ⟨driver_chars% "State.Good := " +++ number.source +++ driver_chars% ";\n                  State.Expected := N;",
      fun e p => (number.run e p).map (fun n => {p with expected := n})⟩
  let noCalls : Test :=
    ⟨driver_chars% "State.Owner = Package_Root or else State.Owner in 1 .. Info.Protected_Routine_Count",
     fun e p => match p.data.owner with
       | some .root => true
       | some (.caller (.routine i)) => decide (i ≤ e.unit.analysis.packageInfo.protectedRoutineCount)
       | _ => false⟩
  let zero := requireAlso ⟨driver_chars% "N = 0", fun _ p => decide (p.expected = 0)⟩
  (seqAt load (driver_chars% r###"
                  --  Neither package elaboration nor any protected action
                  --  contains a call, including in an unused operation.
                  "###) (branch 18 noCalls zero skip)).wrap
    (driver_chars% "declare\n                  N : Natural;\n               begin\n                  ")
    (driver_chars% "\n               end;")

/-- T is a local constant, established exactly once by the surrounding
declare block. The write selectors encode both array and subscript. -/
abbrev Target := Fragment (Input → Parser → Symbol → Symbol → Option Parser)

def assignment (c : Column) : Fragment (Cells → c.Index → Cells) :=
  let name := match c with
    | .calls => driver_chars% "Evidence.Calls (State.Owner) (T)"
    | .locks => driver_chars% "Evidence.Locks (State.Owner)"
    | .runtime => driver_chars% "Evidence.Runtime_Calls (State.Owner) (Op)"
    | .localRuntime => driver_chars% "Evidence.Local_Runtime_Calls (State.Owner - Procedure_Base) (Op)"
  ⟨name +++ driver_chars% " := True;", fun a i => a.write c i⟩

def testSource : Fragment (Job → Caller → Nat → Bool) :=
  ⟨driver_chars% "Source_Edge (State.Owner, T, Info)", sourceTest.run⟩

def lockTarget : Target :=
  let lock := assignment .locks
  let set := update (driver_chars% "State.Has_Locking_Call") (fun p => {p with data.locked := true})
  ⟨driver_chars% r###"State.Good := State.Field = 5 and then State.Owner <= Info.Routine_Count
                       and then T in 1 .. Info.Protected_Routine_Count and then "### +++ testSource.source +++
    driver_chars% ";\n                     if State.Good then\n                        " +++ lock.source +++
    nl 24 +++ set.source +++ driver_chars% "\n                     end if;",
   fun e p owner target => match owner, target with
    | .caller who, .caller (.routine i) =>
      if p.field = 5 ∧ holds e.unit.analysis.packageInfo (.routine i) = true ∧ testSource.run e.unit who i = true
      then set.run e {p with data.bits := lock.run p.data.bits who} else none
    | _, _ => none⟩

def packageTarget : Fragment (Job → Parser → Symbol → Nat → Option Parser) :=
  let call := assignment .calls
  ⟨driver_chars% "State.Good := " +++ testSource.source +++
    driver_chars% ";\n                           if State.Good and then State.Owner <= Info.Routine_Count then\n                              " +++
    call.source +++ driver_chars% "\n                           end if;",
   fun u p owner target => match owner with
    | .caller who => if testSource.run u who target
      then some {p with data.bits := call.run p.data.bits (who, target)} else none
    | _ => none⟩

def runtimeTarget : Fragment (Parser → Symbol → Names.Operation → Option Parser) :=
  let runtime := assignment .runtime
  let localRuntime := assignment .localRuntime
  ⟨driver_chars% r###"declare
                              Op : constant Names.Operation_Kind := Names.Operation_Kind'Val (T - Runtime_Symbol'First);
                           begin
                              if State.Owner in Owner_Id then
                                 "### +++ runtime.source +++ driver_chars% r###"
                              elsif State.Owner in Procedure_Base + 1 .. Procedure_Base + Main_Procedures.Count then
                                 "### +++ localRuntime.source +++ driver_chars% "\n                              else\n                                 " +++
    reject.source +++ driver_chars% "\n                              end if;\n                           end;",
   fun p owner op => match owner with
     | .caller who => some {p with data.bits := runtime.run p.data.bits (who, op)}
     | .proc i => some {p with data.bits := localRuntime.run p.data.bits (i, op)}
     | _ => none⟩

def dispatch : Target :=
  let localEdge : Fragment (Job → Symbol → Symbol → Bool) :=
    ⟨driver_chars% "Local_Edge (State.Owner, T, Main_Functions, Main_Procedures)", localTest.run⟩
  ⟨driver_chars% "if T in 1 .. Info.Routine_Count then\n                           " +++ packageTarget.source +++
    driver_chars% "\n                        elsif T in Runtime_Symbol then\n                           " +++ runtimeTarget.source +++
    driver_chars% "\n                        else\n                           State.Good := Main and then " +++ localEdge.source +++
    driver_chars% ";\n                        end if;",
    fun e p s t => match t with
     | .caller (.routine i) => packageTarget.run e.unit p s i
     | .runtime op => runtimeTarget.run p s op
     | _ => if e.main && localEdge.run e.unit s t then some p else none⟩

def directTarget : Target :=
  let room : Fragment (Parser → Bool) :=
    ⟨driver_chars% "State.Edges < State.Expected", fun p => decide (p.edges < p.expected)⟩
  let fresh : Fragment (Parser → Symbol → Bool) :=
    ⟨driver_chars% "not State.Targets (T)", fun p t => decide (t ∉ p.targets)⟩
  let record : Fragment (Parser → Symbol → Parser) :=
    ⟨driver_chars% "State.Targets (T) := True;", fun p t => {p with targets := p.targets ++ [t]}⟩
  let bump : Fragment (Parser → Parser) :=
    ⟨driver_chars% "State.Edges := State.Edges + 1;", fun p => {p with edges := p.edges + 1}⟩
  ⟨driver_chars% "State.Good := " +++ room.source +++ driver_chars% " and then " +++ fresh.source +++
    driver_chars% " and then T /= Unknown;\n                     if State.Good then\n                        " +++
    record.source +++ nl 24 +++ bump.source +++ nl 24 +++ dispatch.source +++
    driver_chars% "\n                     end if;",
   fun e p s t => if room.run p && fresh.run p t then dispatch.run e (bump.run (record.run p t)) s t else none⟩

def targetBlock : Command :=
  let locking := isKind .locking
  ⟨driver_chars% "declare\n                  T : constant Symbol := " +++ resolveItem.source +++
    driver_chars% ";\n               begin\n                  if " +++ locking.source +++
    driver_chars% " then\n                     " +++ lockTarget.source +++
    driver_chars% "\n                  else\n                     " +++ directTarget.source +++
    driver_chars% "\n                  end if;\n               end;",
   fun e p => do
     let t ← resolveItem.run e p
     let s ← p.data.owner
     if locking.run e p then lockTarget.run e p s t else directTarget.run e p s t⟩

def edge : Command :=
  branch 12 (fieldIs 3) readOwner <|
  elsif 12 (both (isKind .direct) (fieldIs 4)) countBlock <|
  elsif 12 (both (isKind .locking) (fieldIs 4)) (check object) (els 12 targetBlock)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Ali.Native
