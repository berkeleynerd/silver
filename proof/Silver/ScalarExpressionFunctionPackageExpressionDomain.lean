module

public import Silver.ScalarExpressionFunctionPackageInvocation

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages PackageBindings Occurrence Occurrence.Mixed Initializers ScalarReadEffects

private theorem projected_width (origin : ReadEffects.Context) (answer : Option (ParsedInput ReadExpression)) :
    (NativeInput.projected origin answer).reads.stateReads.length = maxStates := by
  cases answer <;> simp only [NativeInput.projected, Option.map_none, Option.getD_none,
    NativeInput.invalid, noReads, emptyStateSet, List.length_replicate, Option.map_some, Option.getD_some,
    NativeInput.parsedResult, ReadEffects.complete, unionReads, stateUnion, List.length_map, List.length_range]

attribute [local irreducible] NativeInput.callsAt NativeInput.readAt initializerLengths

/-- The actual expression callback always returns bounded cursor and native
mask storage. This is independent of the safety of any called routine and
includes rejected input and either missing closing token. -/
theorem expression_domain (file : OriginalFile) (ctx : ParseContext) (position : Nat)
    (mark : FunctionTypeResult) (catalog : Visibility.Catalog) :
    let result := MainPhysical.expression file file.prefixBytes ctx position mark catalog
    result.after ≤ file.prefixBytes.length + 1 ∧ result.reads.stateReads.length = maxStates := by
  let text := file.prefixBytes
  let facts := ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)
  let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow
    (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths text ctx)
  let start := fixedAfter text position "(" false
  have bounded : start ≤ text.length + 1 := fixedAfter_result_bound text position "(" false (by decide)
  have width : (NativeInput.implementation.eval calls (RoutineReturn.formal mark) start).reads.stateReads.length = maxStates := by
    rw [NativeInput.reached_projection bounded]
    exact projected_width _ _
  unfold MainPhysical.expression
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  change (NativeBody.implementation.eval text calls mark start).after ≤ text.length + 1 ∧
    (NativeBody.implementation.eval text calls mark start).reads.stateReads.length = maxStates
  simp only [NativeBody.implementation, NativeBody.Tree.eval]
  by_cases missing : start = 0
  · simp only [missing, ↓reduceIte, NativeInput.invalid, noReads, emptyStateSet, List.length_replicate,
      Nat.zero_le, and_self]
  · rw [ite_eq_right missing]
    dsimp only [NativeBody.close]
    split
    · exact ⟨Nat.zero_le _, List.length_replicate⟩
    · exact ⟨fixedAfter_result_bound text _ ";" false (by decide), width⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
