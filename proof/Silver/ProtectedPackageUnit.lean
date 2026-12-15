module

public import Silver.ProtectedBodyNative
public import Silver.ProtectedBodyRejection
public import Silver.ApplicationPackageUnitSimulation

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageUnit
open ApplicationNative ApplicationPackageBodies ApplicationPackageProcedure
open ApplicationPackageUnit.Native

/-- Both in-out parameters are written before Package_Body_At inspects the
returned position. The accepted flag and the original package text survive
this call on every path. -/
def afterProtected (locals : Locals) (result : CompletionResult) : Locals :=
  (locals.set .state "globals" result.globals).set .metadata "info" result.info

def protectedResult (reader : BodyFrame.CompletionReader) (locals : Locals) : Outcome :=
  if (locals .metadata "info").protectedObject ≠ {} then
    let result := reader (locals .source "text") (locals .state "globals") (locals .metadata "info")
    ⟨afterProtected locals result, decide (result.globals.position = 0)⟩
  else ⟨locals, false⟩

def protectedStep (calls : UnitCalls) := protectedResult (BodyFrame.readBodyWith calls.completionAt)

private theorem protected_call (calls : UnitCalls) (procedures : ProcedureCalls) (fuel : Nat) (locals : Locals) :
    protectedCommands.eval (modelFunctions calls) procedures fuel locals =
      some (protectedResult procedures.protectedBody locals) := by
  by_cases declared : (locals .metadata "info").protectedObject ≠ {}
  · by_cases failed : (procedures.protectedBody (locals .source "text")
        (locals .state "globals") (locals .metadata "info")).globals.position = 0
    all_goals
      dsimp only [protectedCommands, protectedResult, afterProtected, ApplicationPackageProcedure.Command.list,
        List.foldr, ApplicationPackageProcedure.Command.eval, Primitive.eval, Outcome.bind, Place.set,
        Place.expression, Expr.eval, Field.get, modelFunctions, text, info, globals, position, Locals.set]
      simp_all
  · dsimp only [protectedCommands, protectedResult, ApplicationPackageProcedure.Command.eval, Expr.eval, Field.get,
      modelFunctions, info]
    simp_all

theorem protectedCommands_meaning (calls : UnitCalls) (fuel : Nat) (locals : Locals) :
    protectedCommands.eval (modelFunctions calls) (modelProcedures calls) fuel locals =
      some (protectedStep calls locals) := protected_call calls (modelProcedures calls) fuel locals

def continueUnit (calls : UnitCalls) (fuel : Nat) (locals : Locals) : Option Outcome :=
  (objectLoop calls fuel locals).bind fun objects => objects.bind fun afterObjects =>
    (routineLoop calls fuel afterObjects).bind fun routines => routines.bind fun afterRoutines =>
      some (footerStep calls afterRoutines)

private theorem bind_running (outcome : Outcome) (next : Locals → Option Outcome)
    (running : outcome.returned = false) : outcome.bind next = next outcome.locals := by
  simp only [Outcome.bind, running, Bool.false_eq_true, ↓reduceIte]

theorem commands_meaning (calls : UnitCalls) (fuel : Nat) (locals : Locals) :
    currentCommands.eval (modelFunctions calls) (modelProcedures calls) fuel locals =
      (prefixStep calls locals).bind fun header => (protectedStep calls header).bind (continueUnit calls fuel) := by
  change (prefixCommands.eval _ _ _ locals).bind (fun first => first.bind (fun header =>
    (protectedCommands.eval _ _ _ header).bind (fun result => result.bind (fun started =>
      ((ApplicationPackageProcedure.Command.whileLoop objectLoopTest objectLoopBody).eval _ _ _ started).bind (fun result =>
        result.bind (fun objects =>
          ((ApplicationPackageProcedure.Command.whileLoop (.lt (.field .infoCompleted info) (.field .routineCount info)) routineLoopBody).eval
            _ _ _ objects).bind (fun result => result.bind (footerCommands.eval _ _ _)))))))) = _
  have footer : footerCommands.eval (modelFunctions calls) (modelProcedures calls) fuel =
      (fun locals => some (footerStep calls locals)) := funext (footerCommands_meaning calls fuel)
  rw [footer]
  simp only [prefixCommands_meaning, protectedCommands_meaning, objectLoop_meaning,
    routineLoop_meaning, Option.bind_some]
  rfl

theorem body_equation (calls : UnitCalls) (fuel : Nat) (locals : Locals) :
    currentBody.eval (modelFunctions calls) (modelProcedures calls) fuel locals =
      ((prefixStep calls (initializedLocals calls locals)).bind fun header =>
        (protectedStep calls header).bind (continueUnit calls fuel)).map Outcome.locals := by
  change (currentCommands.eval _ _ fuel (initializedLocals calls locals)).map _ = _
  rw [commands_meaning]

/-- The old package execution is recovered when the reached header has no
protected object. Both early rejection and the whole ordinary suffix agree. -/
theorem ordinary_equation (calls : UnitCalls) (fuel : Nat) (locals : Locals)
    (absent : ((prefixStep calls (initializedLocals calls locals)).locals .metadata "info").protectedObject = {}) :
    currentBody.eval (modelFunctions calls) (modelProcedures calls) fuel locals =
      body.eval (modelFunctions calls) (modelProcedures calls) fuel locals := by
  rw [body_equation, body_meaning]
  simp only [execute, executeCommands, continueUnit, Outcome.bind, protectedStep, protectedResult, absent,
    ne_eq, not_true_eq_false, ↓reduceIte, Bool.false_eq_true]

private theorem declared_step (base : UnitCalls) (step : BodyFrame.Step) (locals : Locals)
    (declared : (locals .metadata "info").protectedObject ≠ {}) :
    let result := BodyFrame.readBody step (locals .source "text") (locals .state "globals") (locals .metadata "info")
    protectedStep {base with completionAt := step.read} locals =
      ⟨afterProtected locals result, decide (result.globals.position = 0)⟩ := ite_eq_left declared

theorem entered_original {base : UnitCalls} {step : BodyFrame.Step} {locals : Locals} (declared : (locals .metadata "info").protectedObject ≠ {})
    (live : (protectedStep {base with completionAt := step.read} locals).returned = false) :
    let next := (protectedStep {base with completionAt := step.read} locals).locals
    let prior := locals .state "globals"
    let read := BodyFrame.readBody step (locals .source "text") prior (locals .metadata "info")
    BodyFrame.BodyRead step (locals .source "text") prior (locals .metadata "info") read ∧
      next .state "globals" = read.globals ∧ next .metadata "info" = read.info ∧
      next .source "text" = locals .source "text" ∧ next .truth "accepted" = locals .truth "accepted" := by
  rw [declared_step base step locals declared] at live ⊢
  exact ⟨BodyFrame.readBody_source rfl (of_decide_eq_false live), rfl, rfl, rfl, rfl⟩

/-- A rejected protected body exits before the object and routine loops.
Its metadata identifies the precise failed header, private frame, operation
or footer and retains all writes that preceded the failure. -/
theorem failed_original {base : UnitCalls} {step : BodyFrame.Step} {locals : Locals} (declared : (locals .metadata "info").protectedObject ≠ {})
    (failed : (protectedStep {base with completionAt := step.read} locals).returned = true) :
    let next := (protectedStep {base with completionAt := step.read} locals).locals
    next .state "globals" = Compose.invalidState ∧
      BodyFrame.Rejection step (locals .source "text") (locals .state "globals") (locals .metadata "info")
        (next .metadata "info") ∧ next .truth "accepted" = locals .truth "accepted" := by
  rw [declared_step base step locals declared] at failed ⊢
  obtain ⟨invalid, rejected⟩ := BodyFrame.readBody_rejection (step := step) rfl (of_decide_eq_true failed)
  exact ⟨invalid, rejected, rfl⟩

/-- Observe both early exits before the ordinary suffix at the level
of the enclosing typed procedure, including its initially false out flag. -/
theorem header_rejected (calls : UnitCalls) (fuel : Nat) (locals : Locals)
    (rejected : (prefixStep calls (initializedLocals calls locals)).returned = true) :
    let header := (prefixStep calls (initializedLocals calls locals)).locals
    currentBody.eval (modelFunctions calls) (modelProcedures calls) fuel locals = some header ∧
      header .truth "accepted" = false := by
  dsimp only
  rw [body_equation]
  simp only [Outcome.bind, rejected, ↓reduceIte, Option.map_some, true_and]
  exact (prefixStep_stable calls (initializedLocals calls locals)).2

theorem protected_rejected (base : UnitCalls) (step : BodyFrame.Step) (fuel : Nat) (locals : Locals) :
    let calls := {base with completionAt := step.read}
    let header := prefixStep calls (initializedLocals calls locals)
    let text := header.locals .source "text"
    let outer := header.locals .state "globals"
    let info := header.locals .metadata "info"
    let result := BodyFrame.readBody step text outer info
    header.returned = false → info.protectedObject ≠ {} → result.globals.position = 0 →
      currentBody.eval (modelFunctions calls) (modelProcedures calls) fuel locals =
        some (afterProtected header.locals result) ∧
      observed (afterProtected header.locals result) = ⟨result.info, false⟩ ∧
      BodyFrame.Rejection step text outer info result.info := by
  dsimp only
  intro running declared failed
  have rejected := (BodyFrame.readBody_rejection (step := step) rfl failed).2
  refine ⟨?_, ?_, rejected⟩
  · rw [body_equation]
    simp only [Outcome.bind, running, Bool.false_eq_true, ↓reduceIte,
      declared_step base step _ declared, failed, decide_true, Option.map_some]
  · have untouched := (prefixStep_stable {base with completionAt := step.read}
        (initializedLocals {base with completionAt := step.read} locals)).2
    exact congrArg (fun accepted => ApplicationAdmission.BodyResult.mk _ accepted) untouched

attribute [local irreducible] BodyFrame.readBodyWith

/-- Acceptance by the enclosing unit forces the protected action declarations
to have been read on the original private frame. The ordinary suffix starts
from exactly their successor, with the recorded frame and metadata writes. -/
theorem accepted_protected (base : UnitCalls) (step : BodyFrame.Step) (fuel : Nat) (locals out : Locals) :
    let calls := {base with completionAt := step.read}
    let header := prefixStep calls (initializedLocals calls locals)
    let text := header.locals .source "text"
    let outer := header.locals .state "globals"
    let info := header.locals .metadata "info"
    let result := BodyFrame.readBody step text outer info
    currentBody.eval (modelFunctions calls) (modelProcedures calls) fuel locals = some out →
    out .truth "accepted" = true → info.protectedObject ≠ {} →
      BodyFrame.BodyRead step text outer info result ∧
      ∃ suffix, continueUnit calls fuel (afterProtected header.locals result) = some suffix ∧ suffix.locals = out := by
  dsimp only
  let calls := {base with completionAt := step.read}
  let header := prefixStep calls (initializedLocals calls locals)
  let result := BodyFrame.readBody step (header.locals .source "text") (header.locals .state "globals")
    (header.locals .metadata "info")
  intro ran accepted declared
  by_cases early : header.returned = true
  · obtain ⟨halted, flag⟩ := header_rejected calls fuel locals early
    have eq := Option.some.inj (halted.symm.trans ran)
    rw [← eq, flag] at accepted
    contradiction
  have continuing : header.returned = false := Bool.eq_false_iff.mpr early
  by_cases invalid : result.globals.position = 0
  · obtain ⟨halted, flags, _⟩ := protected_rejected base step fuel locals continuing declared invalid
    have eq := Option.some.inj (halted.symm.trans ran)
    have flag := congrArg ApplicationAdmission.BodyResult.accepted flags
    change (afterProtected header.locals result) .truth "accepted" = false at flag
    rw [← eq] at accepted
    exact False.elim (Bool.noConfusion (flag.symm.trans accepted))
  · rw [body_equation] at ran
    change (header.bind fun start => (protectedStep calls start).bind (continueUnit calls fuel)).map Outcome.locals = some out at ran
    have proceed := declared_step base step header.locals declared
    change protectedStep calls header.locals = ⟨afterProtected header.locals result, decide (result.globals.position = 0)⟩ at proceed
    rw [bind_running header _ continuing, proceed] at ran
    have running : (Outcome.mk (afterProtected header.locals result)
        (decide (result.globals.position = 0))).returned = false := by
      exact decide_eq_false invalid
    rw [bind_running _ _ running] at ran
    exact ⟨BodyFrame.readBody_source rfl invalid, Option.map_eq_some_iff.mp ran⟩

structure Checked (tokens : List String) : Prop where
  header : SourceBridge.procedureHeader "package_body_at" "is" tokens = some SourceChecks.unitHeader
  code : SourceChecks.ordinaryProcedure "package_body_at" tokens = some (currentBody.render functionNames)
  protectedBody : BodyFrame.Native.Checked tokens
  stateRow : StateDeclarationSource.Checked tokens

end Silver.Packages.ProtectedObjects.PackageUnit
