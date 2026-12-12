module

public import Silver.ProtectedPackageUnitTotal
public import Silver.ProtectedCompletionTables
public import Silver.ApplicationPackageRoutineHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageUnit
open Compose ApplicationNative ApplicationPackageProcedure ApplicationPackageBodies
open ApplicationPackageUnit.Native
open ScalarFunctions.ExpressionFunctions.PackageNative

attribute [local irreducible] Completion.run BodyFrame.readBodyWith currentBody

/-- Acceptance exposes the actual complete procedure execution. A fuel
failure cannot be observed as an accepted unit. No initial-state premise is
needed to recover this witness. -/
theorem read_accepted {calls : UnitCalls} {locals : Locals}
    (accepted : (read calls locals).accepted = true) :
    ∃ out, currentBody.eval (modelFunctions calls) (modelProcedures calls)
      ((locals .source "text").length + 2) locals = some out ∧
      observed out = read calls locals ∧ out .truth "accepted" = true := by
  cases ran : currentBody.eval (modelFunctions calls) (modelProcedures calls)
      ((locals .source "text").length + 2) locals with
  | none =>
    simp only [read, ran, Option.map_none, Option.getD_none] at accepted
    contradiction
  | some out =>
    have same := read_observed ran
    exact ⟨out, rfl, same.symm, show (observed out).accepted = true from by rw [← same]; exact accepted⟩

private theorem object_phase {calls text before rows after}
    (history : StateObjects calls text before rows after) : after.phase = .routines := by
  induction history with
  | finished => rfl
  | added _ _ _ _ _ _ _ ih => exact ih

private theorem routine_states {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result) :
    result.info.states = before.info.states := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    rfl
  | @added row later result phase pending parsed advanced rest ih =>
    change Completion.run expression calls text row.before.globals row.before.info = row.result at parsed
    have present : (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    have same := (Completion.accepted_tables present).2.2.1
    rw [parsed] at same
    exact ih.trans same

/-- The suffix begins with the exact state table returned by Protected_Body_At.
Its object rows append to that prefix; each subsequent completion keeps the
whole table. This interface deliberately admits a nonempty initial table. -/
structure SuffixHistory (calls : UnitCalls) (text : Source) (before : UnitState)
    (result : ApplicationAdmission.BodyResult) where
  objects : List StateObject
  routinesStart : UnitState
  rows : List RoutineRead
  declarations : StateObjects calls text before objects routinesStart
  completions : RoutineHistory calls text routinesStart rows result
  states : result.info.states = before.info.states ++ objects.map (fun row => stateDeclaration row.object)

/-- An accepted current package unit retains the protected declaration/body
trace followed by the complete object, routine and footer history. The
completion callback is the full protected reader in both native loops. -/
theorem protected_history (base : UnitCalls) (expression : RunExpression) (completion : Completion.Calls)
    (locals : Locals) :
    let step := Completion.step expression completion
    let calls := {base with completionAt := step.read}
    let header := prefixStep calls (initializedLocals calls locals)
    let text := header.locals .source "text"
    let outer := header.locals .state "globals"
    let info := header.locals .metadata "info"
    let body := BodyFrame.readBody step text outer info
    (read calls locals).accepted = true → info.protectedObject ≠ {} →
      BodyFrame.BodyRead step text outer info body ∧
      Nonempty (SuffixHistory calls text ⟨body.globals, body.info, .objects⟩ (read calls locals)) := by
  dsimp only
  let step := Completion.step expression completion
  let calls := {base with completionAt := step.read}
  let header := prefixStep calls (initializedLocals calls locals)
  let text := header.locals .source "text"
  let body := BodyFrame.readBody step text (header.locals .state "globals") (header.locals .metadata "info")
  intro accepted declared
  obtain ⟨out, ran, observed, positive⟩ := read_accepted accepted
  obtain ⟨bodyRead, suffix, continued, same⟩ := accepted_protected base step _ locals out ran positive declared
  refine ⟨bodyRead, ?_⟩
  have stable : Stable text (afterProtected header.locals body) :=
    ⟨rfl, (prefixStep_stable calls (initializedLocals calls locals)).2⟩
  have execution := loops_simulation stable continued
  rw [same, observed] at execution
  obtain ⟨objects, next, declarations, rest⟩ := unitExecution_state_objects execution accepted rfl
  obtain ⟨rows, routines⟩ := unitExecution_routines rest accepted (object_phase declarations)
  exact ⟨⟨objects, next, rows, declarations, routines, (routine_states routines).trans declarations.table⟩⟩

/-- The native header retains the declaration owner, state prefix and
operation tables supplied by the specification, on every header path. -/
theorem header_tables (calls : UnitCalls) (locals : Locals) :
    let initial := locals .metadata "info"
    let info := (prefixStep calls (initializedLocals calls locals)).locals .metadata "info"
    info.protectedObject = initial.protectedObject ∧ info.states = initial.states ∧
      info.routines = initial.routines ∧ info.parameters = initial.parameters ∧
      info.protectedStateCount = initial.protectedStateCount ∧
      info.protectedRoutineCount = initial.protectedRoutineCount ∧ info.completed = initial.completed := by
  dsimp only
  rw [prefixStep_info]
  split <;> simp only [(initializedLocals_fields calls locals).2.1, and_self]

theorem accepted_header {calls : UnitCalls} {locals : Locals}
    (accepted : (read calls locals).accepted = true) :
    (prefixStep calls (initializedLocals calls locals)).returned = false := by
  obtain ⟨out, ran, observed, positive⟩ := read_accepted accepted
  apply Bool.eq_false_iff.mpr
  intro early
  obtain ⟨stopped, flag⟩ := header_rejected calls _ locals early
  have same := Option.some.inj (stopped.symm.trans ran)
  rw [← same, flag] at positive
  contradiction

/-- In the owner-absent branch, the suffix still executes the current full
completion callback. The ordinary shell equation never replaces that reader
with the obsolete CompletionCalls model. -/
theorem ordinary_history (base : UnitCalls) (expression : RunExpression) (completion : Completion.Calls)
    (locals : Locals) :
    let calls := {base with completionAt := Completion.run expression completion}
    let header := prefixStep calls (initializedLocals calls locals)
    let text := header.locals .source "text"
    (read calls locals).accepted = true → (header.locals .metadata "info").protectedObject = {} →
      Nonempty (SuffixHistory calls text (stateAt header.locals .objects) (read calls locals)) := by
  dsimp only
  let calls := {base with completionAt := Completion.run expression completion}
  let header := prefixStep calls (initializedLocals calls locals)
  intro accepted absent
  change (header.locals .metadata "info").protectedObject = {} at absent
  have running := accepted_header accepted
  obtain ⟨out, ran, observed, positive⟩ := read_accepted accepted
  rw [body_equation] at ran
  change (header.bind fun start => (protectedStep calls start).bind (continueUnit calls _)).map Outcome.locals = some out at ran
  have running' : header.returned = false := running
  simp only [Outcome.bind, running', Bool.false_eq_true, ↓reduceIte,
    protectedStep, protectedResult, absent, ne_eq, not_true_eq_false] at ran
  obtain ⟨suffix, continued, same⟩ := Option.map_eq_some_iff.mp ran
  have stable : Stable (header.locals .source "text") header.locals :=
    ⟨rfl, (prefixStep_stable calls (initializedLocals calls locals)).2⟩
  have execution := loops_simulation stable continued
  rw [same, observed] at execution
  obtain ⟨objects, next, declarations, rest⟩ := unitExecution_state_objects execution accepted rfl
  obtain ⟨rows, routines⟩ := unitExecution_routines rest accepted (object_phase declarations)
  exact ⟨⟨objects, next, rows, declarations, routines, (routine_states routines).trans declarations.table⟩⟩

/-- Every accepted unit has one of these two source-selected histories.
Both cases retain the specification's state table through the full suffix. -/
theorem accepted_history (base : UnitCalls) (expression : RunExpression) (completion : Completion.Calls)
    (locals : Locals) :
    let step := Completion.step expression completion
    let calls := {base with completionAt := step.read}
    let header := prefixStep calls (initializedLocals calls locals)
    let text := header.locals .source "text"
    let outer := header.locals .state "globals"
    let info := header.locals .metadata "info"
    let body := BodyFrame.readBody step text outer info
    (read calls locals).accepted = true →
      (info.protectedObject = {} ∧ Nonempty (SuffixHistory calls text (stateAt header.locals .objects) (read calls locals))) ∨
      (info.protectedObject ≠ {} ∧ BodyFrame.BodyRead step text outer info body ∧
        Nonempty (SuffixHistory calls text ⟨body.globals, body.info, .objects⟩ (read calls locals))) := by
  dsimp only
  intro accepted
  by_cases absent : ((prefixStep {base with completionAt := (Completion.step expression completion).read}
      (initializedLocals {base with completionAt := (Completion.step expression completion).read} locals)).locals
      .metadata "info").protectedObject = {}
  · exact .inl ⟨absent, ordinary_history base expression completion locals accepted absent⟩
  · exact .inr ⟨absent, protected_history base expression completion locals accepted absent⟩

end Silver.Packages.ProtectedObjects.PackageUnit
