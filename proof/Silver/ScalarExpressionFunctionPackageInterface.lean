module

public import Silver.ApplicationPackageRoutineValidity

@[expose] public section

namespace Silver.ApplicationPackageDeclarations
open PackageBindings ScalarFunctions

private theorem written_scalar_domain (kind : ScalarKind) {bounds : Integer.Interval} (bounded : bounds.Bounded)
    (nonempty : bounds.isEmpty = false) :
    (match kind with | .integer => ScalarType.integer bounds | .boolean => .boolean).Valid := by
  cases kind with
  | integer => exact ⟨bounded, by simpa [Integer.Interval.isEmpty] using nonempty⟩
  | boolean => trivial

/-- Completed metadata checks source domain ordering and each routine's
formal slice. The declared bounds come from the typed input table at the
start of completion, independently of any later body span or effect mask. -/
theorem InterfaceDomains.from_completed_declarations {text : Text} {initial final : Metadata}
    (initialTyped : initial.Typed) (completed : validMetadata text final = true)
    (parameters : final.parameters.map formalDeclaration = initial.parameters.map formalDeclaration)
    (routines : final.routines.map routineDeclaration = initial.routines.map routineDeclaration) :
    InterfaceDomains initial := by
  have lengths : final.parameters.length = initial.parameters.length := by
    simpa only [List.length_map] using congrArg List.length parameters
  have formal {id : Nat} (positive : 0 < id) (inside : id ≤ final.parameters.length) : (final.parameterAt id).domain.Valid := by
    have written := congrArg Formal.bounds (declared_parameter_at parameters id)
    have typed := initial.parameterAt_typed initialTyped positive (Nat.le_trans inside (Nat.le_of_eq lengths))
    have bound : (final.parameterAt id).bounds.Bounded := (show (final.parameterAt id).bounds = (initial.parameterAt id).bounds from written) ▸ typed.2.2.2.2.1
    have valid := validMetadata_parameter completed positive inside
    simp only [parameterValid, Bool.and_eq_true, Bool.not_eq_true'] at valid
    exact written_scalar_domain (final.parameterAt id).kind bound valid.2
  have after : InterfaceDomains final := by
    constructor
    · intro arg member
      obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp member
      have selected : final.parameterAt (i + 1) = arg := by
        simpa only [Metadata.parameterAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] using same
      rw [← selected]
      exact formal (by omega) (by omega)
    · intro item member
      have retained : routineDeclaration item ∈ initial.routines.map routineDeclaration :=
        routines ▸ List.mem_map.mpr ⟨item, member, rfl⟩
      obtain ⟨prior, declared, equal⟩ := List.mem_map.mp retained
      have bounded : item.resultBounds.Bounded := by
        have bounds := congrArg Routine.resultBounds equal
        change prior.resultBounds = item.resultBounds at bounds
        rw [← bounds]
        obtain ⟨_, _, _, _, _, _, _, _, _, _, domain, _⟩ := initialTyped.2.2.2.2.2.2.2.2.2.2.1 prior declared
        exact domain
      obtain ⟨i, inside, same⟩ := List.mem_iff_getElem.mp member
      have selected : final.routineAt (i + 1) = item := by
        simpa only [Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] using same
      have checked := validMetadata_routine completed (identity := i + 1) (by omega) (by omega)
      have arguments : ∀ arg ∈ item.formals final, arg.domain.Valid := by
        intro arg member
        obtain ⟨offset, active, rfl⟩ := List.mem_map.mp member
        have slot := routine_formal_index checked (offset := offset) (selected ▸ List.mem_range.mp active)
        rw [selected] at slot
        exact formal slot.1 slot.2
      cases kind : item.kind with
      | procedure =>
        simp only [Routine.signature, kind, Packages.RoutineSignature.Valid, ScalarProcedures.Signature.Valid]
        intro arg present
        obtain ⟨native, member, rfl⟩ := List.mem_map.mp present
        exact ⟨arguments native member, Or.inr native.domain_scalar⟩
      | function =>
        simp only [routineValid, Bool.and_eq_true, selected, kind, ↓reduceIte, Bool.not_eq_true'] at checked
        simp only [Routine.signature, kind, Packages.RoutineSignature.Valid]
        refine ⟨?_, written_scalar_domain item.resultKind bounded checked.1.2.1, item.result_scalar⟩
        intro domain present
        obtain ⟨arg, member, rfl⟩ := List.mem_map.mp present
        exact arguments arg member
  exact after.of_declarations parameters.symm routines.symm

end Silver.ApplicationPackageDeclarations
