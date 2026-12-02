module

public import Silver.ScalarCallIntegerFullActuals
public import Silver.ScalarCallIntegerFullReached

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate ScalarExpression.Native

/-- At a reached Integer call, the original argument grammar itself supplies
the call's type checks and nested occurrence facts. Only the physical actual
reader equality is taken from the strictly-later induction hypothesis. -/
theorem reached_call {file : OriginalFile} {ctx : ParseContext}
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (model : ActiveFlow → Flow)
    {defs packages} (capture : ScalarFunctions.Frame)
    (locals : catalogSignatures catalog.locals ctx.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (lengths : ConditionGrammar file.prefixBytes)
    (ready : ReachedContext (file := file) ctx model (selectedBodies catalog defs packages capture) lengths)
    (facts : ActiveFlow)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded) (arrays : ctx.ArraysReady file.prefixBytes)
    (ranges : ∀ item ∈ ctx.arrayNames, item.typeId ≠ 0 →
      NamedArrayParameters.componentIntervalsFit item.viewDescriptor (model facts).scalars = true)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result) {p : Nat}
    (children : ∀ formal q, p < q → q ≤ file.prefixBytes.length + 1 →
      read formal q = NativeInput.projected ⟨ctx, catalog, policy.watch⟩
        ((((reachedSource file ctx catalog policy.mask model (selectedBodies catalog defs packages capture) lengths).atFlow
          ctx policy.mask model (selectedBodies catalog defs packages capture) facts).input policy.mode).read formal q))
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (typed : ResultType (UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .integer read).toResult) :
    let r := reachedSource file ctx catalog policy.mask model (selectedBodies catalog defs packages capture) lengths
    let g := (r.atFlow ctx policy.mask model (selectedBodies catalog defs packages capture) facts).input policy.mode
    UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .integer read =
      integerResult ⟨ctx, catalog, policy.watch⟩ (selectedBodies catalog defs packages capture) (model facts)
        ((readWrittenCall file.text ctx catalog policy.mask g.read p .integer).map (callResult file p .integer)) := by
  let bodies := selectedBodies catalog defs packages capture
  let r := reachedSource file ctx catalog policy.mask model bodies lengths
  let g := (r.atFlow ctx policy.mask model bodies facts).input policy.mode
  have previous : r.Valid ctx model bodies := reachedDepth_valid ready _
  apply function_from_suffix catalog policy (model facts) capture locals summaries completed g read children
    start bound ready.original typed
  intro formal q value later bounded source
  exact source.checked (Nat.le_trans start (Nat.le_of_lt later)) bounded
    (previous.integer policy.mode facts compatible path) (previous.condition policy.mode)
    compatible path arrays ranges

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
