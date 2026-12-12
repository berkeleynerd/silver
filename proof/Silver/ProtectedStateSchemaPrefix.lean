module

public import Silver.PackageMetadataSemantics

@[expose] public section

namespace Silver.PackageBindings

/-- Appending ordinary state declarations keeps each protected component's
original index, declared domain and initial value in the complete schema. -/
theorem Metadata.stateSchema_prefix {before after : Metadata}
    (states : before.states <+: after.states) : before.stateSchema <+: after.stateSchema := by
  apply List.prefix_iff_eq_take.mpr
  simp only [Metadata.stateSchema, List.length_map, List.length_range,
    ← List.map_take, List.take_range, Nat.min_eq_left states.length_le]
  apply List.map_congr_left
  intro index member
  have left : index < before.states.length := List.mem_range.mp member
  have right : index < after.states.length := Nat.lt_of_lt_of_le left states.length_le
  simp only [Metadata.stateAt, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem left, List.getElem?_eq_getElem right, Option.getD_some]
  rw [states.getElem left]

theorem Metadata.stateSchema_valid_of_prefix {before after : Metadata}
    (states : before.states <+: after.states) (valid : after.stateSchema.Valid) :
    before.stateSchema.Valid := by
  have retained := Metadata.stateSchema_prefix states
  exact ⟨(retained.map Packages.StateDeclaration.cell).sublist.nodup valid.1,
    fun declaration member => valid.2 declaration (retained.subset member)⟩

end Silver.PackageBindings
