module

public import Silver.ProtectedActionLibraryHistory

@[expose] public section

namespace Silver.Packages

/-- Every executable procedure entry, including raw dispatch identities,
comes from its corresponding effect-table row. -/
def RoutineLibrary.EntriesLinked (library : RoutineLibrary) : Prop :=
  ∀ id entry, library.procedureAt id = some entry →
    ∃ row, lookupRoutine library.effects id = some row ∧ entry.effects = row.effects

theorem RoutineLibrary.empty_entriesLinked : RoutineLibrary.empty.EntriesLinked :=
  fun _ _ absent => nomatch absent

theorem RoutineLibrary.EntriesLinked.covered {library : RoutineLibrary} {info : PackageBindings.Metadata}
    (linked : library.EntriesLinked)
    (members : library.effects = ApplicationPackageCalls.completedEnvironment info) :
    ∀ id entry, library.procedureAt id = some entry → entry.effects.CoveredBy info.stateSchema := by
  intro id entry selected
  obtain ⟨row, found, same⟩ := linked id entry selected
  rw [members] at found
  have positive := (lookupRoutine_before found).1
  simp only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte,
    ApplicationPackageCalls.completedEnvironment, List.getElem?_map] at found
  obtain ⟨item, chosen, equal⟩ := Option.map_eq_some_iff.mp found
  rw [← equal] at same
  rw [same]
  exact item.effects_covered info

end Silver.Packages

namespace Silver.ScalarFunctions.Occurrence.Mixed.PackageBody
open Packages

theorem Body.extend_entriesLinked {body : Body} {schema : StateSchema} {library : RoutineLibrary}
    (linked : library.EntriesLinked)
    (length : library.environment.signatures.length = library.effects.length) :
    (body.extend schema library).EntriesLinked := by
  intro id entry selected
  change library.nextProcedure (body.procedureEntry schema) id = some entry at selected
  dsimp only [RoutineLibrary.nextProcedure] at selected
  split at selected
  · rename_i last
    cases signature : body.signature with
    | function sig => simp only [Body.procedureEntry, signature, reduceCtorEq] at selected
    | procedure sig =>
      simp only [Body.procedureEntry, signature, Option.some.injEq] at selected
      subst entry
      refine ⟨⟨body.signature, body.effects⟩, ?_, rfl⟩
      change lookupRoutine (library.effects ++ [⟨body.signature, body.effects⟩]) id = _
      simp [lookupRoutine, last, length]
  · obtain ⟨row, found, same⟩ := linked id entry selected
    have bounds := lookupRoutine_before found
    refine ⟨row, ?_, same⟩
    change lookupRoutine (library.effects ++ [⟨body.signature, body.effects⟩]) id = _
    simpa only [lookupRoutine, Nat.ne_of_gt bounds.1, ↓reduceIte,
      List.getElem?_append_left (show id - 1 < library.effects.length by omega)] using found

end Silver.ScalarFunctions.Occurrence.Mixed.PackageBody

namespace Silver.Packages.ProtectedObjects.ActionRuntime
open ScalarFunctions.ExpressionFunctions

/-- The actual action history preserves entry-to-summary correspondence.
This covers every selected procedure entry, not only completed ordinals. -/
theorem LibraryHistory.entriesLinked {file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary}
    (history : LibraryHistory file calls declarationCalls specText specResult seeds p library rows finalP finalLibrary)
    (linked : library.EntriesLinked)
    (length : library.environment.signatures.length = library.effects.length) : finalLibrary.EntriesLinked := by
  induction history with
  | nil => exact linked
  | @cons p library row rows finalP finalLibrary i source checked later ih =>
    apply ih (ScalarFunctions.Occurrence.Mixed.PackageBody.Body.extend_entriesLinked linked length)
    change (library.environment.signatures ++ [_]).length = (library.effects ++ [_]).length
    simp only [List.length_append, List.length_singleton, length]

end Silver.Packages.ProtectedObjects.ActionRuntime
