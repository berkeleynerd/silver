module

public import Silver.ProtectedGetterReading
public import Silver.ScalarCallConditionNativeActuals

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Getter
open PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarAssociations ScalarReadEffects

/-- The protected selector changes the outer head only. Its actuals use the
same suffix-local input traversal as an ordinary call, on success and failure. -/
theorem input_suffix {file : OriginalFile} (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (g : InputGrammar file.prefixBytes ReadExpression)
    {read reference : FunctionBindings.Formal → Nat → NativeInput.Result} {p : Nat} (kind : FunctionBindings.ScalarKind)
    (source : ∀ f q, q ≤ file.prefixBytes.length + 1 →
      reference f q = NativeInput.projected ⟨ctx, catalog, watch⟩ (g.read f q))
    (same : ∀ f q, p < q → q ≤ file.prefixBytes.length + 1 → read f q = reference f q)
    (bounded : p ≤ file.prefixBytes.length + 1) :
    UserCall.implementation.eval file ctx catalog mask watch p kind read true =
      UserCall.implementation.eval file ctx catalog mask watch p kind reference true := by
  unfold UserCall.Body.eval
  cases chosen : UserCall.implementation.head file.text ctx catalog mask p kind true with
  | none => rfl
  | some head =>
    have selected := header_iff.mp chosen
    have name := selected.bounds bounded
    exact congrArg (UserCall.returned catalog watch head.callee kind)
      (UserCall.arguments_suffix file.text catalog head.callee g ⟨ctx, catalog, watch⟩
        source same selected.opening name.1 name.2)

end Silver.Packages.ProtectedObjects.Getter
