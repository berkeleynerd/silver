module

public import Silver.ProtectedCallableSchema
public import Silver.ProtectedActionLibraryCoverage
public import Silver.ProtectedStateSchemaPrefix

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Packages PackageBindings ApplicationPackageCalls

private theorem signature_same_parameters {before after : Metadata} (parameters : after.parameters = before.parameters)
    (row : Routine) : row.signature after = row.signature before := by
  simp only [Routine.signature, Routine.formals, Metadata.parameterAt, parameters]

private theorem routine_member {info : Metadata} {id : Nat}
    (positive : 0 < id) (inside : id ≤ info.completed) (available : info.completed ≤ info.routines.length) :
    info.routineAt id ∈ info.routines.take info.completed := by
  have index : id - 1 < info.routines.length := by omega
  have first : id - 1 < info.completed := by omega
  apply List.mem_of_getElem? (i := id - 1)
  simp only [List.getElem?_take_of_lt first, Metadata.routineAt, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem index, Option.getD_some]

/-- Appending state declarations does not change executable dispatch or
routine ordinals. The native mask bounds supply the decoded-effect equality;
the checked action history supplies coverage for every executable entry. -/
theorem PrefixFacts.append_states {before after : Metadata} {p : Prefix} {library : RoutineLibrary}
    (prior : PrefixFacts before p library) (linked : library.EntriesLinked)
    (states : before.states <+: after.states) (valid : after.stateSchema.Valid)
    (routines : after.routines = before.routines) (parameters : after.parameters = before.parameters)
    (completed : after.completed = before.completed) (available : before.completed ≤ before.routines.length)
    (decoded : ∀ row ∈ before.routines.take before.completed,
      after.effectCells row.mayRead = before.effectCells row.mayRead ∧
      after.effectCells row.mayWrite = before.effectCells row.mayWrite) : PrefixFacts after p library := by
  have schema := Metadata.stateSchema_prefix states
  obtain ⟨ordinary, fullSchema⟩ := schema
  have rows (id : Nat) : after.routineAt id = before.routineAt id := by
    simp only [Metadata.routineAt, routines]
  have effects (row : Routine) (member : row ∈ before.routines.take before.completed) :
      row.effects after = row.effects before := by
    simp only [Routine.effects, (decoded row member).1, (decoded row member).2]
  have members : completedEnvironment after = completedEnvironment before := by
    simp only [completedEnvironment, routines, completed]
    apply List.map_congr_left
    intro row member
    rw [signature_same_parameters parameters, effects row member]
  have environmentCovered : ∀ id row, Packages.lookupRoutine library.effects id = some row →
      row.effects.CoveredBy before.stateSchema := by
    intro id row found
    rw [prior.members] at found
    have positive := (lookupRoutine_before found).1
    simp only [Packages.lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte,
      completedEnvironment, List.getElem?_map] at found
    obtain ⟨item, chosen, same⟩ := Option.map_eq_some_iff.mp found
    rw [← same]
    exact item.effects_covered before
  refine ⟨?_, prior.length.trans completed.symm, ?_, ?_, prior.members.trans members.symm,
    ?_, prior.localOn, ?_, ?_, ?_⟩
  · rw [← fullSchema]
    exact prior.valid.append_ordinary
  · intro i f selected
    have index := (List.getElem?_eq_some_iff.mp selected).1
    have count := prior.length
    have member := routine_member (info := before) (by omega : 0 < i + 1)
      (by omega : i + 1 ≤ before.completed) available
    rw [rows, (decoded _ member).1]
    exact prior.reads i f selected
  · intro i slot selected
    rw [rows]
    cases slot with
    | none => exact prior.slots i none selected
    | some f =>
      obtain ⟨kind, first, signature⟩ := prior.slots i (some f) selected
      exact ⟨kind, first, (signature_same_parameters parameters _).trans signature⟩
  · rw [← fullSchema]
    exact prior.typed.append_ordinary prior.localOn.footprints (fullSchema ▸ valid) environmentCovered
  · rw [← fullSchema]
    exact prior.agrees.append_ordinary
  · rw [← fullSchema]
    exact prior.validProcedures.append_ordinary (fullSchema ▸ valid) (linked.covered prior.members)
  · intro id positive active kind
    have inside : id ≤ before.completed := by omega
    obtain ⟨entry, selected, signature, summary, footprint⟩ :=
      prior.procedureSlots id positive inside (by simpa only [rows] using kind)
    refine ⟨entry, selected, ?_, ?_, ?_⟩
    · rw [rows, signature_same_parameters parameters]
      exact signature
    · simpa only [rows] using summary
    · rw [rows, effects _ (routine_member positive inside available)]
      exact footprint

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
