module

public import Silver.ScalarInitializerPackageOriginalEffects
public import Silver.ScalarInitializerPackageLocality
public import Silver.ScalarExpressionFunctionPackageEffects
public import Silver.ScalarInitializerPackageReaderShapes

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Predicate Compose Packages PackageStored ExpressionFunctions

/-- Each original Integer row keeps the scalar locality of its actual parsed
operand and every nested argument, together with the same earlier prefix. -/
theorem integer_shape {file : OriginalFile} {scope : Scope} {span i mutable domain}
    {g : Grammar file.prefixBytes IntegerOperand} {caller bodies p flow value} {prior : Prefix}
    (earlier : scope.earlier = prior.bodies)
    (shapes : PackageShape.GrammarShape g ReadEffects.Locality.integerScalar)
    (bounded : p ≤ file.prefixBytes.length + 1)
    (checked : checkInteger g caller bodies p flow = some value) :
    (originalInteger file span scope i mutable domain value).PackageShape prior := by
  obtain ⟨parsed, selected, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨bounds, _, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have shape := shapes ((g.recognizes bounded).mp selected)
  exact ⟨earlier, shape.1, shape.2⟩

theorem boolean_shape {file : OriginalFile} {scope : Scope} {span i mutable}
    {g : Grammar file.prefixBytes BooleanOperand} {caller bodies p flow value} {prior : Prefix}
    (earlier : scope.earlier = prior.bodies)
    (shapes : PackageShape.GrammarShape g ReadEffects.Locality.booleanScalar)
    (bounded : p ≤ file.prefixBytes.length + 1)
    (checked : checkBoolean g caller bodies p flow = some value) :
    (originalBoolean file span scope i mutable value).PackageShape prior := by
  obtain ⟨parsed, selected, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨flows, _, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have shape := shapes ((g.recognizes bounded).mp selected)
  exact ⟨earlier, shape.1, shape.2⟩

/-- The exact native read mask covers the original declaration's whole
footprint. Earlier calls contribute their stored summaries, and every nested
argument contributes its own reads. The original ordinary-routine or protected-action
catalogue role is retained throughout. -/
theorem integer_covered {file : OriginalFile} {scope : Scope} {span i mutable domain value}
    {native : ParseContext} {bound : Nat} {prior : Prefix} {mask : PackageBindings.StateSet}
    (layout : scope.layout = ApplicationPackageFrameLayout.layout bound scope.catalog.library native)
    (role : scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)
    (capacity : scope.catalog.library.states.length ≤ PackageBindings.maxStates)
    (stored : prior.StoredReads scope.catalog.library)
    (reads : mask = (ReadEffects.complete ⟨native, scope.catalog, none⟩
      (.integer value.original.value.term) value.original.value.entries).stateReads) :
    ∀ cell ∈ (originalInteger file span scope i mutable domain value).packageReads prior,
      cell ∈ scope.catalog.library.effectCells mask := by
  have covered := ReadEffects.complete_covered ⟨native, scope.catalog, none⟩ (Or.inr role) capacity bound prior.reads
    stored.covered (.integer value.original.value.term) value.original.value.entries
  rw [reads]
  simpa only [Declaration.packageReads, Target.packageReads, originalInteger, Scope.withEntries, layout,
    ReadEffects.Covers] using covered

theorem boolean_covered {file : OriginalFile} {scope : Scope} {span i mutable value}
    {native : ParseContext} {bound : Nat} {prior : Prefix} {mask : PackageBindings.StateSet}
    (layout : scope.layout = ApplicationPackageFrameLayout.layout bound scope.catalog.library native)
    (role : scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)
    (capacity : scope.catalog.library.states.length ≤ PackageBindings.maxStates)
    (stored : prior.StoredReads scope.catalog.library)
    (reads : mask = (ReadEffects.complete ⟨native, scope.catalog, none⟩
      (.boolean value.original.value.term) value.original.value.entries).stateReads) :
    ∀ cell ∈ (originalBoolean file span scope i mutable value).packageReads prior,
      cell ∈ scope.catalog.library.effectCells mask := by
  have covered := ReadEffects.complete_covered ⟨native, scope.catalog, none⟩ (Or.inr role) capacity bound prior.reads
    stored.covered (.boolean value.original.value.term) value.original.value.entries
  rw [reads]
  simpa only [Declaration.packageReads, Target.packageReads, originalBoolean, Scope.withEntries, layout,
    ReadEffects.Covers] using covered

end Silver.ScalarFunctions.Initializers.PackagePhysical
