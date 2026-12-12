module

public import Silver.ScalarExpressionFunctionPackageInvocation
public import Silver.ScalarControlPackageInstalled

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages PackageBindings Occurrence Occurrence.Mixed Initializers ScalarReadEffects

private theorem projected_width (origin : ReadEffects.Context) (answer : Option (ParsedInput ReadExpression)) :
    (NativeInput.projected origin answer).reads.stateReads.length = maxStates ∧
      (NativeInput.projected origin answer).reads.directCallees.length = maxRoutines := by
  cases answer <;> simp only [NativeInput.projected, Option.map_none, Option.getD_none,
    NativeInput.invalid, noReads, emptyStateSet, emptyRoutineSet, List.length_replicate, Option.map_some, Option.getD_some,
    NativeInput.parsedResult, ReadEffects.complete, unionReads, stateUnion, unionCallees, List.length_map, List.length_range,
    and_self]

attribute [local irreducible] NativeInput.callsAt NativeInput.readAt initializerLengths

/-- The actual expression callback always returns bounded cursor and native
mask storage. This is independent of the safety of any called routine and
includes rejected input and either missing closing token. -/
theorem expression_domain (file : OriginalFile) (ctx : ParseContext) (position : Nat)
    (mark : FunctionTypeResult) (catalog : Visibility.Catalog) :
    let result := MainPhysical.expression file file.prefixBytes ctx position mark catalog
    result.after ≤ file.prefixBytes.length + 1 ∧ result.reads.stateReads.length = maxStates ∧
      result.reads.directCallees.length = maxRoutines := by
  let text := file.prefixBytes
  let facts := ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)
  let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow
    (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths text ctx)
  let start := fixedAfter text position "(" false
  have bounded : start ≤ text.length + 1 := fixedAfter_result_bound text position "(" false (by decide)
  have width : (NativeInput.implementation.eval calls (RoutineReturn.formal mark) start).reads.stateReads.length = maxStates ∧
      (NativeInput.implementation.eval calls (RoutineReturn.formal mark) start).reads.directCallees.length = maxRoutines := by
    rw [NativeInput.reached_projection bounded]
    exact projected_width _ _
  unfold MainPhysical.expression
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  change (NativeBody.implementation.eval text calls mark start).after ≤ text.length + 1 ∧
    (NativeBody.implementation.eval text calls mark start).reads.stateReads.length = maxStates ∧
    (NativeBody.implementation.eval text calls mark start).reads.directCallees.length = maxRoutines
  simp only [NativeBody.implementation, NativeBody.Tree.eval]
  by_cases missing : start = 0
  · simp only [missing, ↓reduceIte, NativeInput.invalid, noReads, emptyStateSet, emptyRoutineSet, List.length_replicate,
      Nat.zero_le, and_self]
  · rw [ite_eq_right missing]
    dsimp only [NativeBody.close]
    split
    · exact ⟨Nat.zero_le _, List.length_replicate, List.length_replicate⟩
    · exact ⟨fixedAfter_result_bound text _ ";" false (by decide), width⟩

/-- Representation preservation for the selected expression arm precedes
the semantic prefix fold. It does not assume a function's safe evaluation or
the final metadata interface check. -/
theorem expression_installed_domain {file : OriginalFile} {globals : ParserState} {info : Metadata}
    (valid : Compose.Expressions.ValidText file.prefixBytes) (framed : ApplicationPackageDeclarations.ReaderFrame file.prefixBytes globals)
    (typed : info.Typed) (calls : OrdinaryCalls)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (run (MainPhysical.expression file) calls file.prefixBytes globals info).globals.position ≠ 0) :
    let out := run (MainPhysical.expression file) calls file.prefixBytes globals info
    ApplicationPackageDeclarations.ReaderFrame file.prefixBytes out.globals ∧ out.info.Typed := by
  let h := packageHeader file.prefixBytes globals info
  obtain ⟨room, _, _, _, arm, parsed, installed⟩ := accepted_arm present
  have signed : h.signature.info.Typed := ApplicationPackageDeclarations.readSignature_completion_typed valid globals framed info typed
  have index : h.index ≤ maxRoutines := Nat.le_trans (Nat.succ_le_of_lt room) typed.2.2.2.2.2.1
  have native := expression_domain file h.context h.frame.position (mark h) h.catalog
  change (if selected file.prefixBytes h then Arm.expression else .ordinary ordinaryTree).eval
    (MainPhysical.expression file) calls file.prefixBytes globals h = some arm at parsed
  rw [ite_eq_left chosen] at parsed
  change expressionResult globals (MainPhysical.expression file file.prefixBytes h.context h.frame.position (mark h) h.catalog) = some arm at parsed
  dsimp only [expressionResult] at parsed
  split at parsed
  · contradiction
  · cases parsed
    rw [installed]
    exact ArmResult.installed_domain _ h globals valid framed signed
      (ApplicationPackageDeclarations.MetadataTypes.routine_at signed h.index) index native.1 native.2.1 List.length_replicate native.2.2

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
