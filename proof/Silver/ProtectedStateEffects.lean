module

public import Silver.ProtectedStateSchemaPrefix
public import Silver.PackageInterfaces

@[expose] public section

namespace Silver.PackageBindings

/-- A bounded native state mask denotes exactly the same cells after state
rows append. No out-of-prefix bit is silently ignored in this transport. -/
theorem Metadata.effectCells_prefix {before after : Metadata} {mask : StateSet}
    (states : before.states <+: after.states) (capacity : after.states.length ≤ maxStates)
    (bounded : within mask before.states.length = true) : after.effectCells mask = before.effectCells mask := by
  have ordered := states.length_le
  have size : before.states.length + (after.states.length - before.states.length) = after.states.length := by
    omega
  have empty : ((List.range (after.states.length - before.states.length)).map
      (before.states.length + ·)).filter (fun index => StateSet.get mask (index + 1)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro index member
    obtain ⟨offset, bound, rfl⟩ := List.mem_map.mp member
    have range := List.mem_range.mp bound
    exact Bool.eq_false_iff.mp ((within_iff mask before.states.length).mp bounded
      (before.states.length + offset + 1) (by omega) (by omega) (by omega))
  have filtered : (List.range after.states.length).filter (fun index => StateSet.get mask (index + 1)) =
      (List.range before.states.length).filter (fun index => StateSet.get mask (index + 1)) := by
    rw [← size, List.range_add, List.filter_append, empty, List.append_nil]
  simp only [Metadata.effectCells, filtered]
  apply List.map_congr_left
  intro index member
  have inside : index < before.states.length := List.mem_range.mp (List.mem_filter.mp member).1
  have afterInside : index < after.states.length := Nat.lt_of_lt_of_le inside states.length_le
  simp only [Metadata.stateAt, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem inside, List.getElem?_eq_getElem afterInside, Option.getD_some,
    states.getElem inside]

/-- The final native metadata guard explicitly confines each protected
operation's read and write masks to protected components. -/
theorem protected_routine_masks {text : Text} {info : Metadata} {id : Nat}
    (valid : validMetadata text info = true) (positive : 0 < id)
    (active : id ≤ info.routines.length) (locked : id ≤ info.protectedRoutineCount) :
    within (info.routineAt id).mayRead info.protectedStateCount = true ∧
      within (info.routineAt id).mayWrite info.protectedStateCount = true := by
  have checked := validMetadata_routine valid positive active
  simp only [routineValid, locked, ↓reduceIte, Bool.and_eq_true] at checked
  have action := checked.1.1.1.1.2
  exact ⟨action.1.1.1.1.2, action.1.1.1.2⟩

end Silver.PackageBindings
