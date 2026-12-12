module

public import Silver.ProtectedPackageUnitOrigins
public import Silver.ProtectedStateEffects

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

namespace Completion

theorem accepted_scopes {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    (run expression calls text globals info).info.protectedStateCount = info.protectedStateCount ∧
      (run expression calls text globals info).info.protectedRoutineCount = info.protectedRoutineCount := by
  obtain ⟨_, _, _, _, result, _, installed⟩ := accepted_arm present
  rw [installed]
  change (readSignature text globals info true).info.protectedStateCount = info.protectedStateCount ∧
    (readSignature text globals info true).info.protectedRoutineCount = info.protectedRoutineCount
  have retained := (readSignature_exec text globals info true).retains_fields
  exact ⟨by simpa only [SignatureStates.unchangedFields] using congrArg Metadata.protectedStateCount retained,
    by simpa only [SignatureStates.unchangedFields] using congrArg Metadata.protectedRoutineCount retained⟩

end Completion

namespace BodyFrame

theorem Completions.routine_count {expression completion text inner info rows result}
    (history : Completions (Completion.step expression completion) text inner info rows result)
    (present : result.globals.position ≠ 0) : result.info.routines.length = info.routines.length := by
  induction history with
  | done => rfl
  | rejected => exact False.elim (present rfl)
  | next inside moved rest ih =>
    have tables := (Completion.accepted_tables (Nat.ne_of_gt (Nat.zero_lt_of_lt moved))).2.2.2.1
    exact (ih present).trans tables.lengths.2

theorem Completions.scopes {expression completion text inner info rows result}
    (history : Completions (Completion.step expression completion) text inner info rows result)
    (present : result.globals.position ≠ 0) :
    result.info.protectedStateCount = info.protectedStateCount ∧
      result.info.protectedRoutineCount = info.protectedRoutineCount := by
  induction history with
  | done => exact ⟨rfl, rfl⟩
  | rejected => exact False.elim (present rfl)
  | next inside moved rest ih =>
    have current := Completion.accepted_scopes (Nat.ne_of_gt (Nat.zero_lt_of_lt moved))
    exact ⟨(ih present).1.trans current.1, (ih present).2.trans current.2⟩

theorem BodyRead.scopes {expression completion text outer info result}
    (body : BodyRead (Completion.step expression completion) text outer info result) :
    result.info.protectedStateCount = info.protectedStateCount ∧
      result.info.protectedRoutineCount = info.protectedRoutineCount := by
  obtain ⟨saved, inner, rows, ended, entry, history, live, _, _, _, metadata, _, _⟩ := body.source
  have same := history.scopes live
  rw [metadata, entry.name] at *
  exact same

/-- The completed protected pass leaves exactly its operation prefix and
component table, before the ordinary object segment begins. -/
theorem BodyRead.prefix_shape {expression completion text outer info result}
    (body : BodyRead (Completion.step expression completion) text outer info result) :
    result.info.protectedStateCount = result.info.states.length ∧
      result.info.completed = result.info.protectedRoutineCount ∧
      result.info.completed ≤ result.info.routines.length := by
  obtain ⟨saved, inner, rows, ended, entry, history, live, completed, _, _, metadata, _, _⟩ := body.source
  have lengths := history.routine_count live
  rw [entry.name] at lengths
  have scopes := body.scopes
  have states := body.states
  refine ⟨?_, ?_, ?_⟩
  · rw [scopes.1, states]
    exact entry.components.2
  · have finalCompleted : result.info.completed = info.protectedRoutineCount := by
      rw [metadata]
      exact completed
    exact finalCompleted.trans scopes.2.symm
  · rw [metadata]
    change ended.info.completed ≤ ended.info.routines.length
    rw [completed, lengths]
    exact entry.routines.2

end BodyFrame

namespace PackageUnit

/-- The object segment changes exactly the state table. In particular,
all callable entries, formal rows and protected scope counts are retained. -/
theorem object_metadata {calls text before rows after}
    (history : StateObjects calls text before rows after) :
    after.info = {before.info with states := after.info.states} := by
  induction history with
  | finished => rfl
  | added _ _ _ _ _ _ _ ih => exact ih

/-- Only the next routine row changes at each current completion. This
relation tracks every earlier completed row through the entire suffix. -/
structure RetainedPrefix (before after : Metadata) : Prop where
  completed : before.completed ≤ after.completed
  count : after.routines.length = before.routines.length
  states : after.states = before.states
  stateScope : after.protectedStateCount = before.protectedStateCount
  routineScope : after.protectedRoutineCount = before.protectedRoutineCount
  rows : ∀ id, 0 < id → id ≤ before.completed → after.routineAt id = before.routineAt id

theorem RetainedPrefix.refl (info : Metadata) : RetainedPrefix info info :=
  ⟨Nat.le_refl _, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem RetainedPrefix.trans {before middle after}
    (first : RetainedPrefix before middle) (second : RetainedPrefix middle after) : RetainedPrefix before after :=
  ⟨Nat.le_trans first.completed second.completed, second.count.trans first.count,
    second.states.trans first.states, second.stateScope.trans first.stateScope,
    second.routineScope.trans first.routineScope, fun id positive active =>
      (second.rows id positive (Nat.le_trans active first.completed)).trans (first.rows id positive active)⟩

theorem completion_prefix {text globals info expression calls}
    (present : (Completion.run expression calls text globals info).globals.position ≠ 0) :
    RetainedPrefix info (Completion.run expression calls text globals info).info := by
  obtain ⟨next, _, states, tables, _⟩ := Completion.accepted_tables present
  have scope := Completion.accepted_scopes present
  refine ⟨by omega, tables.lengths.2, states, scope.1, scope.2, ?_⟩
  intro id positive active
  simp only [Metadata.routineAt, List.getD_eq_getElem?_getD,
    tables.otherRoutines (id - 1) (by omega : id - 1 ≠ info.completed)]

theorem routine_prefix {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result) :
    RetainedPrefix before.info result.info := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact .refl _
  | @added row later result phase pending parsed advanced _ ih =>
    change Completion.run expression calls text row.before.globals row.before.info = row.result at parsed
    have live : (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have current := completion_prefix live
    rw [parsed] at current
    exact current.trans ih

/-- The final native guard is read at the actual final metadata, then
transported to each completed protected row preceding the ordinary suffix. -/
theorem RetainedPrefix.protected_masks {before after : Metadata} (retained : RetainedPrefix before after)
    {text : Text} (valid : validMetadata text after = true) (available : before.completed ≤ before.routines.length)
    {id : Nat} (positive : 0 < id) (active : id ≤ before.completed) (locked : id ≤ before.protectedRoutineCount) :
    within (before.routineAt id).mayRead before.protectedStateCount = true ∧
      within (before.routineAt id).mayWrite before.protectedStateCount = true := by
  have bounds : id ≤ after.routines.length := by rw [retained.count]; omega
  have lockedAfter : id ≤ after.protectedRoutineCount := by rw [retained.routineScope]; exact locked
  have masks := protected_routine_masks valid positive bounds lockedAfter
  rwa [retained.rows id positive active, retained.stateScope] at masks

end PackageUnit
end Silver.Packages.ProtectedObjects
