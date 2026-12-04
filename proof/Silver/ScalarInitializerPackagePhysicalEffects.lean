module

public import Silver.ScalarInitializerPackagePhysicalReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Predicate Compose Packages PackageStored

section FullResults

attribute [local irreducible] reachedSource integerResult

/-- Retain the full Integer initializer result, including the read mask
which Package_Completion_At unions into the routine summary. -/
theorem integer_full {file : OriginalFile} {bound info ctx before state first after}
    (stored : Stored bound info ctx (initializationContext state first after) before)
    (scope : Scope)
    (layout : scope.layout = ApplicationPackageFrameLayout.layout bound info (initializationContext state first after))
    (matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog state.arrayNames.types)
      (scope.earlier (initialState ctx.schema)))
    (path : ctx.path = (booleanDeclarationFacts state).path)
    (mask : 0 < first ∧ first < after) (p : Nat)
    (staticBoolean : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) :
    let c := initializationContext state first after
    (calls file staticBoolean cells).integer file.prefixBytes state p first after scope.catalog =
      integerResult ⟨c, scope.catalog, none⟩ (scope.earlier (initialState ctx.schema)) (scope.flow ctx before)
        (((readers file c ctx scope before ⟨first, after⟩).integer .allElements (PackageStored.initial ctx c)).read p) := by
  let c := initializationContext state first after
  have masked : (⟨c.maskFirst, c.maskAfter⟩ : PackageBindings.NameSpan) = ⟨first, after⟩ := by
    simp only [c, initializationContext, mask.1, mask.2, and_self, ↓reduceIte]
  change (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes) c scope.catalog
    ⟨c.maskFirst, c.maskAfter⟩ (booleanDeclarationFacts state) cells).integer p = _
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl,
    masked, initialFlow first after path, calls_cells stored.arrays cells before.cells]
  have declared : SameDeclarations (CatalogDeclarations.lookup scope.catalog c.arrayTypes)
      (scope.earlier (initialState ctx.schema)) := matched
  rw [CatalogOperands.calls, NativeInput.callsAt_declarations file c scope.catalog _ _ _ _ declared]
  change integerResult _ _ (ArrayBindings.InitializerCells.flow c (PackageStored.initial ctx c) before.cells) _ = _
  rw [stored.initialFlow scope layout]
  rfl

/-- The Boolean callback likewise returns the exact selected condition's
reads. Its explicit policy mask is empty; the context still masks the local
being declared. Rejection preserves the original invalid-condition record. -/
theorem boolean_full {file : OriginalFile} {bound info ctx before state first after}
    (stored : Stored bound info ctx (initializationContext state first after) before)
    (scope : Scope)
    (matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog state.arrayNames.types)
      (scope.earlier (initialState ctx.schema)))
    (path : ctx.path = (booleanDeclarationFacts state).path) (p : Nat)
    (staticBoolean : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage) :
    let c := initializationContext state first after
    (calls file staticBoolean cells).boolean file.prefixBytes state p first after scope.catalog =
      match ((readers file c ctx scope before ⟨0, 0⟩).condition .allElements).read (PackageStored.initial ctx c) p with
      | none => (invalidCondition (PackageStored.initial ctx c), ScalarReadEffects.noReads)
      | some value => (value.result, ReadEffects.complete ⟨c, scope.catalog, none⟩
          (.boolean value.original.value.term) value.original.value.entries) := by
  let c := initializationContext state first after
  change (CatalogOperands.calls (CatalogOperands.fileAt file file.prefixBytes) c scope.catalog
    ⟨0, 0⟩ (booleanDeclarationFacts state) cells).boolean p = _
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl,
    initialFlow first after path, calls_cells stored.arrays cells before.cells]
  have declared : SameDeclarations (CatalogDeclarations.lookup scope.catalog c.arrayTypes)
      (scope.earlier (initialState ctx.schema)) := matched
  rw [CatalogOperands.calls, NativeInput.callsAt_declarations file c scope.catalog _ _ _ _ declared]
  rfl

end FullResults

/-- A positive Integer cursor identifies the very parse whose complete
read mask the physical helper returned. No separate effect witness is assumed. -/
theorem integer_effects {origin : ReadEffects.Context} {bodies flow parsed}
    (accepted : (integerResult origin bodies flow parsed).after ≠ 0) :
    ∃ value, parsed = some value ∧
      (integerResult origin bodies flow parsed).reads =
        ReadEffects.complete origin (.integer value.value.term) value.value.entries := by
  cases parsed with
  | none => exact False.elim (accepted rfl)
  | some value =>
    refine ⟨value, rfl, ?_⟩
    dsimp only [integerResult] at accepted ⊢
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i allowed
      rw [ite_eq_right allowed]
      split at accepted
      · exact False.elim (accepted rfl)
      · rfl

end Silver.ScalarFunctions.Initializers.PackagePhysical
