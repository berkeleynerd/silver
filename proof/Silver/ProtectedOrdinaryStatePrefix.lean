module

public import Silver.ProtectedCallablePrefix
public import Silver.ProtectedRoutinePrefixHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageUnit
open Compose PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- Appending the complete actual ordinary state segment retains the
protected callable library. The final native guard supplies the protected
mask bounds, transported through the later current routine completions. -/
theorem object_callable_prefix {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before objects after rows result}
    (declarations : StateObjects {base with completionAt := Completion.run expression calls} text before objects after)
    (routines : RoutineHistory {base with completionAt := Completion.run expression calls} text after rows result)
    {metadataText : Text} (validMetadata : PackageBindings.validMetadata metadataText result.info = true)
    (typed : result.info.Typed) (schemaValid : result.info.stateSchema.Valid)
    (components : before.info.protectedStateCount = before.info.states.length)
    (onlyActions : before.info.completed ≤ before.info.protectedRoutineCount)
    (available : before.info.completed ≤ before.info.routines.length)
    {p : Prefix} {library : RoutineLibrary} (prior : PrefixFacts before.info p library)
    (linked : library.EntriesLinked) : PrefixFacts after.info p library := by
  have same := object_metadata declarations
  have retained := routine_prefix routines
  have statePrefix : before.info.states <+: after.info.states := ⟨_, declarations.table.symm⟩
  have finalSchema : result.info.stateSchema = after.info.stateSchema :=
    ApplicationPackageRoutineSources.state_schema_equal retained.states
  have capacity : after.info.states.length ≤ maxStates := by
    rw [← retained.states]
    exact typed.2.2.2.2.1
  have availableAfter : after.info.completed ≤ after.info.routines.length := by
    rw [same]
    exact available
  apply prior.append_states linked statePrefix (finalSchema ▸ schemaValid)
    (by rw [same]) (by rw [same]) (by rw [same]) available
  intro row member
  obtain ⟨offset, bound, atOffset⟩ := List.mem_iff_getElem.mp member
  have offsetCompleted : offset < before.info.completed := by
    simpa only [List.length_take, Nat.min_eq_left available] using bound
  have offsetRoutines : offset < before.info.routines.length := Nat.lt_of_lt_of_le offsetCompleted available
  have originalRow : before.info.routineAt (offset + 1) = row := by
    simp only [Metadata.routineAt, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem offsetRoutines, Option.getD_some]
    simpa only [List.getElem_take] using atOffset
  have currentRow : after.info.routineAt (offset + 1) = row := by
    rw [same]
    exact originalRow
  have active : offset + 1 ≤ after.info.completed := by
    rw [same]
    change offset + 1 ≤ before.info.completed
    omega
  have locked : offset + 1 ≤ after.info.protectedRoutineCount := by
    rw [same]
    change offset + 1 ≤ before.info.protectedRoutineCount
    omega
  have masks := retained.protected_masks validMetadata availableAfter (by omega : 0 < offset + 1) active locked
  rw [currentRow, same, components] at masks
  exact ⟨Metadata.effectCells_prefix statePrefix capacity masks.1,
    Metadata.effectCells_prefix statePrefix capacity masks.2⟩

end Silver.Packages.ProtectedObjects.PackageUnit
