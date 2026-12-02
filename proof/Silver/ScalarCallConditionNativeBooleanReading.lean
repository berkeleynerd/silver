module

public import Silver.ScalarCallConditionNativeBooleanArray
public import Silver.ScalarCallConditionNativeBooleanFunction
public import Silver.ScalarCallConditionNativeBooleanObjects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate PackageBindings ScalarExpression.Native

private theorem object_selected {file : OriginalFile} {ctx catalog mask p}
    (choice : flagKind file ctx catalog mask p = .object) : booleanAtomAfter file.prefixBytes ctx p ≠ 0 := by
  simp only [flagKind] at choice
  repeat' split at choice
  all_goals simp_all

/-- Interpret all branches of the Boolean leaf on the original Ada text.
The recursive Integer reader sees the subscript after the opening delimiter.
Function inputs are read in the selected array mode and checked at the
current flow against the original local or package declaration. -/
theorem boolean_leaf_projection {file : OriginalFile} (ctx : ParseContext)
    (cells : ArrayBindings.InitializerCells.Storage) (catalog : Visibility.Catalog) (policy : NativeInput.Policy)
    (facts : ActiveFlow) (model : ActiveFlow → Flow) {defs packages} (capture : ScalarFunctions.Frame)
    (locals : catalogSignatures catalog.locals ctx.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (previous : ReachedReaders file.prefixBytes)
    (meanings : previous.Valid ctx model (selectedBodies catalog defs packages capture))
    (valid : file.Valid) {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (textValid : ValidText file.prefixBytes) (mask : ScalarExpression.ValidMask file.prefixBytes policy.mask.first policy.mask.after)
    (contextMask : ScalarExpression.ValidMask file.prefixBytes ctx.maskFirst ctx.maskAfter) (arrays : ctx.ArraysReady file.prefixBytes)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (path : facts.path.Bounded)
    (ranges : ∀ item ∈ ctx.arrayNames, item.typeId ≠ 0 →
      NamedArrayParameters.componentIntervalsFit item.viewDescriptor (model facts).scalars = true)
    (calls : BooleanLeafCalls) (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (integer : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 →
      calls.integer file.prefixBytes ctx q facts catalog {policy with mode := .noElements} cells =
        integerResult ⟨ctx, catalog, policy.watch⟩ (selectedBodies catalog defs packages capture)
          (model facts) ((previous.integer .noElements facts).read q))
    (function : calls.user ⟨file.prefixBytes, ctx, cells, catalog, policy⟩ p facts .boolean =
      UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .boolean read)
    (children : ∀ formal q, q ≤ file.prefixBytes.length + 1 →
      read formal q = NativeInput.projected ⟨ctx, catalog, policy.watch⟩
        (((previous.atFlow ctx policy.mask model (selectedBodies catalog defs packages capture) facts).input policy.mode).read formal q)) :
    let bodies := selectedBodies catalog defs packages capture
    let args := fun f => (previous.atFlow ctx policy.mask model bodies f).input policy.mode
    booleanLeaf.eval calls ⟨file.prefixBytes, ctx, cells, catalog, policy⟩ p facts =
      leafProjection ⟨ctx, catalog, policy.watch⟩
        ((reachedFlags file ctx catalog policy.mask policy.mode args (previous.integer .noElements) model bodies).read facts p) := by
  let bodies := selectedBodies catalog defs packages capture
  let args := fun f => (previous.atFlow ctx policy.mask model bodies f).input policy.mode
  let frame : Frame := ⟨file.prefixBytes, ctx, cells, catalog, policy⟩
  dsimp only
  rw [boolean_leaf_route]
  cases choice : flagKind file ctx catalog policy.mask p with
  | missing =>
    simp only [reachedFlags, checkedRelations, flagLeaves, Grammar.selected, choice, flagGrammar, emptyGrammar]
    rfl
  | object =>
    have parsed := boolean_object_projection frame model bodies facts p (object_selected choice)
    simpa only [reachedFlags, checkedRelations, flagLeaves, Grammar.selected, choice, flagGrammar] using parsed
  | component =>
    have parsed := boolean_component_projection ctx cells catalog policy p facts (previous.integer .noElements facts)
      model bodies calls choice bound textValid mask contextMask arrays integer
    simpa only [reachedFlags, checkedRelations, flagLeaves, Grammar.selected, choice, flagGrammar] using parsed
  | function =>
    have inputs (f q v) (later : p < q) (last : q ≤ file.prefixBytes.length + 1) (raw : (args facts).At f q v) :=
      ReachedInputAt.checked raw (Nat.le_trans start (Nat.le_of_lt later)) last (meanings.integer policy.mode facts compatible path)
        (meanings.condition policy.mode) compatible path arrays ranges
    have parsed := boolean_function_projection catalog policy facts model capture locals summaries completed (args facts) read
      children start bound valid inputs
    unfold booleanUserResult
    rw [function]
    simpa only [reachedFlags, checkedRelations, flagLeaves, Grammar.selected, choice, flagGrammar] using parsed

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
