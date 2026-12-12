module

public import Silver.ProtectedCompletion

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

theorem Result.stored {text : Source} {globals : ParserState} {info : Metadata}
    (room : info.completed < info.routines.length) (result : Result) :
    let h := packageHeader text globals info
    let out := result.install h globals
    out.info.completed = info.completed + 1 ∧ out.info.states = info.states ∧
      CompletedTables info out.info ∧ out.info.routineAt out.info.completed = result.routine h := by
  let h := packageHeader text globals info
  have signed : CompletedTables info h.signature.info := readSignature_tables text globals info
  have within : info.completed < h.signature.info.routines.length := by
    rw [signed.lengths.2]
    exact room
  have unchanged : routineDeclaration (result.routine h) = routineDeclaration h.item := rfl
  have preserved := SignatureTables.map_set_same routineDeclaration h.signature.info.routines
    (h.index - 1) (result.routine h) {} unchanged
  refine ⟨rfl, readSignature_states text globals info true,
    ⟨⟨signed.declared, signed.outside⟩, preserved.trans signed.routineDeclarations, ?_⟩, ?_⟩
  · intro i different
    change (h.signature.info.routines.set (info.completed + 1 - 1) (result.routine h))[i]? = info.routines[i]?
    rw [Nat.add_one_sub_one, List.getElem?_set_ne different.symm, signed.otherRoutines i different]
  · apply result.installed_routine
    change info.completed + 1 - 1 < _
    simpa only [Nat.add_one_sub_one] using within

/-- Both actual arms advance beyond the incoming completion cursor. A
function can install only the empty write mask, including its block spelling. -/
theorem arm_progress {text globals h expression calls result}
    (parsed : arm expression calls text globals h = some result) :
    globals.position < result.value.following ∧
      (h.item.kind = .function → result.value.writes = emptyStateSet) := by
  unfold arm at parsed
  split at parsed
  · unfold Completion.expression at parsed
    split at parsed
    · contradiction
    · obtain ⟨value, accepted, same⟩ := Option.map_eq_some_iff.mp parsed
      cases same
      unfold expressionResult at accepted
      split at accepted
      · contradiction
      · rename_i advances
        cases accepted
        exact ⟨Nat.lt_of_not_ge advances, fun _ => rfl⟩
  · obtain ⟨_, _, _, _, _, _, returned, closed⟩ := ordinary_source parsed
    obtain ⟨value, ending, same⟩ := Option.map_eq_some_iff.mp closed
    cases same
    obtain ⟨progress, _, stored⟩ := PackageNative.checkedEnding_source ending
    rw [stored]
    exact ⟨progress, fun function => function_read_only function returned⟩

theorem Result.installed_signature (result : Result) (h : PackageHeader) (globals : ParserState)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := result.install h globals
    (out.info.routineAt out.info.completed).signature out.info = h.item.signature h.signature.info := by
  dsimp only
  rw [result.installed_routine h globals room]
  rfl

/-- The complete current reader retains every earlier declaration and
dispatch slot, advances exactly once, and records a read-only getter. -/
theorem accepted_tables {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    let out := run expression calls text globals info
    out.info.completed = info.completed + 1 ∧ out.info.completed ≤ out.info.routines.length ∧
      out.info.states = info.states ∧ CompletedTables info out.info ∧
      let item := out.info.routineAt out.info.completed
      item.kind = .function → (item.effects out.info).writes = [] := by
  obtain ⟨room, _, _, _, result, parsed, installed⟩ := accepted_arm present
  obtain ⟨next, states, tables, row⟩ := result.stored (text := text) (globals := globals) room
  rw [installed]
  refine ⟨next, ?_, states, tables, ?_⟩
  · rw [tables.lengths.2, next]
    exact room
  · dsimp only
    rw [row]
    intro kind
    have empty := (arm_progress parsed).2 kind
    change (result.install (packageHeader text globals info) globals).info.effectCells result.value.writes = []
    rw [empty]
    simp [Metadata.effectCells, ApplicationPackageEffects.emptyStateSet_get]

end Silver.Packages.ProtectedObjects.Completion
