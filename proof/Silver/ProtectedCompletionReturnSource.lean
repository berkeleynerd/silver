module

public import Silver.ProtectedCompletionPhysical
public import Silver.ProtectedActionReturns

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionReturns
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Initializers

/-- A successful function arm of the current completion contains the actual
original return expression. The action context excludes calls and arrays, and
the same native guard establishes the empty write set installed in its row. -/
theorem current_read {file : OriginalFile} {length reader cells base h state scanned returned static}
    (locked : h.inAction = true) (kind : h.item.kind = .function)
    (closed : ClosedFunctionContext (ActionSource.context state))
    (same : SameDeclarations
      (CatalogDeclarations.lookup h.catalog (ActionSource.context state).arrayTypes) static)
    (parsed : Completion.checkedReturn (Completion.originalCalls file length reader cells base)
      file.prefixBytes h (Completion.context (Completion.originalCalls file length reader cells base) h state)
      scanned = some returned) :
    ∃ value,
      RoutineReturn.read file (ActionSource.context state) h.catalog scanned.scan static
        (initializerLengths file.prefixBytes (ActionSource.context state)) (mark h) = some value ∧
      (Completion.originalCalls file length reader cells base).ordinary.returned
        file.prefixBytes (ActionSource.context state) scanned.scan (mark h) h.catalog =
          NativeInput.parsedResult ⟨ActionSource.context state, h.catalog, none⟩ value ∧
      actionExpression value.value = true ∧ returned.writes = emptyStateSet := by
  let c := Completion.originalCalls file length reader cells base
  have ctx := ActionSource.current_context c h state locked rfl
  change Completion.checkedReturn c file.prefixBytes h (Completion.context c h state) scanned = some returned at parsed
  rw [ctx] at parsed
  have readOnly := Completion.function_read_only kind parsed
  have positive : (c.ordinary.returned file.prefixBytes (ActionSource.context state)
      scanned.scan (mark h) h.catalog).after ≠ 0 := by
    unfold Completion.checkedReturn at parsed
    split at parsed
    · contradiction
    · dsimp only at parsed
      split at parsed
      · contradiction
      · rename_i allowed
        have semicolon : c.ordinary.primitives.takeToken file.prefixBytes
            (c.ordinary.returned file.prefixBytes (ActionSource.context state) scanned.scan (mark h) h.catalog).after
              (.symbol ";") ≠ 0 := fun absent => allowed (.inl absent)
        exact Expressions.model_fixed_input_nonzero _ _ ";" false semicolon
  change (ClosedPhysical.returned file file.prefixBytes (ActionSource.context state)
    scanned.scan (mark h) h.catalog).after ≠ 0 at positive
  obtain ⟨value, source, projected⟩ := ClosedPhysical.returned_original same scanned.scan (mark h) positive
  exact ⟨value, source, projected,
    read (ActionSource.locked_role locked) closed rfl (ActionExpressions.lengths closed.noNames) source, readOnly⟩

end Silver.Packages.ProtectedObjects.ActionReturns
