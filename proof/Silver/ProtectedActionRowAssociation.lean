module

public import Silver.ProtectedCurrentInventory

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- A completion updates a signature and its effects, retaining the singleton
declaration that owns the protected prefix. Both completion arms are covered. -/
theorem Completion.accepted_owner {text globals info expression calls}
    (present : (Completion.run expression calls text globals info).globals.position ≠ 0) :
    (Completion.run expression calls text globals info).info.protectedObject = info.protectedObject := by
  obtain ⟨_, _, _, _, result, _, installed⟩ := Completion.accepted_arm present
  rw [installed]
  change (readSignature text globals info true).info.protectedObject = info.protectedObject
  simpa only [SignatureStates.unchangedFields] using
    congrArg Metadata.protectedObject (readSignature_exec text globals info true).retains_fields

namespace BodyFrame

theorem Completions.retained {expression completion text inner info rows result}
    (history : Completions (Completion.step expression completion) text inner info rows result)
    (present : result.globals.position ≠ 0) :
    PackageUnit.RetainedPrefix info result.info ∧ result.info.protectedObject = info.protectedObject := by
  induction history with
  | done => exact ⟨.refl _, rfl⟩
  | rejected => exact False.elim (present rfl)
  | next _ moved _ ih =>
    have live := Nat.ne_of_gt (Nat.zero_lt_of_lt moved)
    exact ⟨(PackageUnit.completion_prefix live).trans (ih present).1,
      (ih present).2.trans (Completion.accepted_owner live)⟩

/-- Look up a physical completion by its zero-based source offset. Its
one-based ordinal and its complete installed metadata survive the rest of the
protected pass. Its incoming state table is exactly the one at entry. -/
theorem Completions.rowAt {expression completion text inner info rows result}
    (history : Completions (Completion.step expression completion) text inner info rows result)
    (present : result.globals.position ≠ 0) :
    ∀ k row, rows[k]? = some row →
      row.info.states = info.states ∧ row.info.completed = info.completed + k ∧
      row.result.info.completed = info.completed + k + 1 ∧
      PackageUnit.RetainedPrefix row.result.info result.info := by
  induction history with
  | done => simp
  | rejected => exact False.elim (present rfl)
  | @next inner info rows result _ moved later ih =>
    have live := Nat.ne_of_gt (Nat.zero_lt_of_lt moved)
    obtain ⟨advanced, _, states, _⟩ := Completion.accepted_tables live
    intro k row found
    cases k with
    | zero =>
      cases Option.some.inj found
      exact ⟨rfl, rfl, advanced, (later.retained present).1⟩
    | succ k =>
      obtain ⟨same, before, after, retained⟩ := ih present k row found
      change ((Completion.step expression completion).read text inner info).info.completed = info.completed + 1 at advanced
      rw [advanced, Nat.add_right_comm _ 1 k] at before after
      exact ⟨same.trans states, before, after, retained⟩

theorem BodyRead.owner {expression completion text outer info result}
    (body : BodyRead (Completion.step expression completion) text outer info result) :
    result.info.protectedObject = info.protectedObject := by
  obtain ⟨_, _, _, _, entry, history, live, _, _, _, footer, _⟩ := body.source
  rw [footer]
  exact (history.retained live).2.trans (by rw [entry.name])

end BodyFrame

theorem PackageUnit.routine_owner {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result) :
    result.info.protectedObject = before.info.protectedObject := by
  induction history with
  | finished _ _ footer =>
    dsimp only [unitStep] at footer
    cases footer
    rfl
  | @added row later result _ _ parsed advanced _ ih =>
    change Completion.run expression calls text row.before.globals row.before.info = row.result at parsed
    have live : (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have same := Completion.accepted_owner live
    rw [parsed] at same
    exact ih.trans same

theorem PackageUnit.suffix_actions {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before objects next rows result}
    (declarations : StateObjects {base with completionAt := Completion.run expression calls} text before objects next)
    (completions : RoutineHistory {base with completionAt := Completion.run expression calls} text next rows result) :
    result.info.protectedObject = before.info.protectedObject ∧
    result.info.protectedRoutineCount = before.info.protectedRoutineCount ∧
    ∀ id, 0 < id → id ≤ before.info.completed →
      result.info.routineAt id = before.info.routineAt id := by
  have owner := PackageUnit.routine_owner completions
  have kept := PackageUnit.routine_prefix completions
  have objects := PackageUnit.object_metadata declarations
  rw [objects] at owner kept
  exact ⟨owner, kept.routineScope, kept.rows⟩

/-- The original validation guard excludes any operation prefix in a package
with no protected declaration. -/
theorem absent_count {text : Text} {info : Metadata}
    (complete : completeMetadata text info = true) (absent : info.protectedObject = {}) :
    info.protectedRoutineCount = 0 := by
  have valid := completeMetadata_valid complete
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have header := valid.2.2.2.1
  simp only [protectedHeaderValid, absent, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at header
  exact header.2.1.2.1

end Silver.Packages.ProtectedObjects

namespace Silver.ApplicationAdmission.Current
open Compose PackageBindings ApplicationUnits ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages.ProtectedObjects

attribute [local irreducible] BodyFrame.readBodyWith

/-- The same owner and protected ordinal boundary pass from the specification
to the body and through the ordinary state and routine suffix. Every completed
action metadata row survives the suffix at its original ordinal. -/
theorem ParsedPackage.action_boundary {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    parsed.actionOuter.info.protectedObject = parsed.specification.info.protectedObject ∧
    parsed.body.info.protectedObject = parsed.actionOuter.info.protectedObject ∧
    parsed.body.info.protectedRoutineCount = parsed.actionOuter.info.protectedRoutineCount ∧
    parsed.actionOuter.info.protectedRoutineCount = parsed.specification.info.protectedRoutineCount ∧
    ∀ id, 0 < id → id ≤ parsed.history.before.info.completed →
      parsed.body.info.routineAt id = parsed.history.before.info.routineAt id := by
  have header := PackageUnit.header_tables
    (PackageReaders.unitCalls file length reader cells base)
    (MainPhysical.Application.unitLocals ambient (sources.prefix .packageBody)
      parsed.specification.exports parsed.specification.info)
  have entry : parsed.history.before.info.protectedObject = parsed.actionOuter.info.protectedObject ∧
      parsed.history.before.info.protectedRoutineCount = parsed.actionOuter.info.protectedRoutineCount := by
    have route := parsed.source_route
    dsimp only at route
    rcases route with ⟨_, ordinary⟩ | ⟨_, body, declared⟩
    · rw [ordinary]
      exact ⟨rfl, rfl⟩
    · rw [declared]
      exact ⟨body.owner, body.scopes.2⟩
  have suffix := PackageUnit.suffix_actions
    (base := PackageReaders.unitCalls file length reader cells base)
    (expression := MainPhysical.expression file)
    (calls := PackageReaders.completionCalls file length reader cells base)
    parsed.sourceSuffix.declarations parsed.sourceSuffix.completions
  exact ⟨header.1, suffix.1.trans entry.1, suffix.2.1.trans entry.2, header.2.2.2.2.2.1, suffix.2.2⟩

end Silver.ApplicationAdmission.Current
