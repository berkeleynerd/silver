module

public import Silver.ProtectedToolProject

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

/-! The protected part of Compile, between Read_Package_Proof and the
library report check. The two callbacks are the value returned by Assess
and the report projection at the *current* context. The latter remains
parametric, so the early returns apply to failed reads as well. -/
namespace Gate

def directory := "obj/gnatprove"
def mainFile := directory ++ "/main~1.spark"

inductive ContextSlot | main

def ContextSlot.name : ContextSlot → List Char
  | .main => driver_chars% "Main_Context"

def ContextSlot.field (slot : ContextSlot) := slot.name ++ driver_chars% ".Ceiling"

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

inductive Condition
  | unresolved (slot : ContextSlot)
  | unread | tooLong | incomplete
  | either (left right : Condition)

def Condition.eval (s : Frame) : Condition → Bool
  | .unresolved slot => (slot.load s).isNone
  | .unread => !s.flags.read
  | .tooLong => s.flags.tooLong
  | .incomplete => !s.flags.complete
  | .either l r => l.eval s || r.eval s

def Condition.render : Condition → List Char
  | .unresolved slot => slot.field ++ driver_chars% " = Package_Reports.Unresolved"
  | .unread => driver_chars% "not Report_Read"
  | .tooLong => driver_chars% "Report_Too_Long"
  | .incomplete => driver_chars% "not Report_Complete"
  | .either l r => l.render ++ driver_chars% " or else " ++ r.render

inductive Failure | assessment | report

def Failure.message : Failure → List Char
  | .assessment => driver_chars% "incomplete protected-call evidence."
  | .report => driver_chars% "missing or incomplete proof evidence."

inductive Statement
  | assess (result : ContextSlot)
  | readProof
  | stopIf (condition : Condition) (failure : Failure)

structure Program where
  protectedBody : List Statement
  mainBody : List Statement
  reportContext : ContextSlot

def program : Program :=
  ⟨[.assess .main, .stopIf (.unresolved .main) .assessment],
   [.readProof, .stopIf (.either .unread .tooLong) .report, .stopIf .incomplete .report], .main⟩

def Statement.render (indent : List Char) : Statement → List Char
  | .assess slot => indent ++ driver_chars% r###"Silver_Protected_Report_Evidence.Assess
              (Report_Directory => Directory & "/"### ++ directory.toList ++
    driver_chars% r###"", Package_Stem => Package_Stem,
               Source => Source, Info => Analysis.Package_Info,
               Main_Functions => Functions, Main_Procedures => Procedures,
               Main_Own_Direct_Uses => Main_Own_Uses, Result => "### ++ slot.field ++ driver_chars% ");\n"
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

/-- Use the argument of Complete_Application_Proof, including the result
written by Assess. A failing read cannot set Report_Complete. -/
def readProof (p : Program) (report : Option Bool → Flags) (s : Frame) : Frame :=
  let context := p.reportContext.load s
  let f := report context
  {s with inspected := if f.read && !f.tooLong then some context else none,
          flags := {f with complete := f.read && !f.tooLong && f.complete}}

def Statement.step (p : Program) (answer : Option Bool) (report : Option Bool → Flags)
    (s : Frame) : Statement → Except Failure Frame
  | .assess slot => .ok (slot.store s answer)
  | .readProof => .ok (Gate.readProof p report s)
  | .stopIf guard failure => if guard.eval s then .error failure else .ok s

def Program.execute (p : Program) (unit : Job) (answer : Option Bool)
    (report : Option Bool → Flags) : Except Failure Frame :=
  let start : Frame := {ceiling := if unit.analysis.packageInfo.protectedObject = {} then some false else none}
  let code := (if mode unit.analysis then p.protectedBody else []) ++ p.mainBody
  code.foldlM (Statement.step p answer report) start

theorem unresolved {unit : Job} (selected : mode unit.analysis = true) (report : Option Bool → Flags) :
    program.execute unit none report = .error .assessment := by
  rw [Program.execute, ite_eq_left selected]
  rfl

theorem decided {unit : Job} (selected : mode unit.analysis = true) (decision : Bool)
    (report : Option Bool → Flags) :
    program.execute unit (some decision) report =
      let flags := report (some decision)
      if flags.read && !flags.tooLong && flags.complete then
        .ok ⟨some decision, some (some decision), flags⟩
      else .error .report := by
  rw [Program.execute, ite_eq_left selected]
  generalize val : report (some decision) = f
  rcases f with ⟨r,t,c⟩
  cases r <;> cases t <;> cases c <;>
    simp [program, List.foldlM, Statement.step, Condition.eval, ContextSlot.store, readProof,
      ContextSlot.load, val, Except.bind, bind, pure, Except.pure]

theorem ordinary {unit : Job} (selected : mode unit.analysis = false)
    (absent : unit.analysis.packageInfo.protectedObject = {}) (answer : Option Bool)
    (report : Option Bool → Flags) :
    program.execute unit answer report =
      let flags := report (some false)
      if flags.read && !flags.tooLong && flags.complete then
        .ok ⟨some false, some (some false), flags⟩
      else .error .report := by
  simp only [Program.execute, absent, selected, Bool.false_eq_true, ↓reduceIte]
  generalize val : report (some false) = f
  rcases f with ⟨r,t,c⟩
  cases r <;> cases t <;> cases c <;>
    simp [program, List.foldlM, Statement.step, Condition.eval, readProof, ContextSlot.load, val,
      Except.bind, bind, pure, Except.pure]

end Gate
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
