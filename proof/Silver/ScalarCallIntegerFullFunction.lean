module

public import Silver.ScalarCallConditionNativeBooleanFunction
public import Silver.ScalarCallIntegerFullExpression

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate ScalarExpression.Native

/-- A physical Integer call returns precisely the inferred declared range,
cursor, one-operand count, staticness and read mask of the original call.
The native return type supplies the range bound, including on malformed
tables; no extra semantic interval hypothesis is inserted. -/
theorem function_projection {file : OriginalFile} {ctx : ParseContext}
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (flow : Flow)
    {defs packages} (capture : ScalarFunctions.Frame)
    (locals : catalogSignatures catalog.locals ctx.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (g : InputGrammar file.prefixBytes ReadExpression)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    (children : ∀ formal q, q ≤ file.prefixBytes.length + 1 →
      read formal q = NativeInput.projected ⟨ctx, catalog, policy.watch⟩ (g.read formal q))
    {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (typed : ResultType (UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .integer read).toResult)
    (inputs : ∀ f q v, p < q → q ≤ file.prefixBytes.length + 1 → g.At f q v →
      PayloadFacts file (callerAt ctx) q v ∧ v.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) v.value.nested (selectedBodies catalog defs packages capture))
        flow (formalType f ctx.arrayTypes) = true) :
    UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .integer read =
      integerResult ⟨ctx, catalog, policy.watch⟩ (selectedBodies catalog defs packages capture) flow
        ((readWrittenCall file.text ctx catalog policy.mask g.read p .integer).map (callResult file p .integer)) := by
  have projected := UserCall.full_projection file ctx catalog policy.mask policy.watch p .integer g read children bound
  rw [projected] at typed ⊢
  cases parsed : readWrittenCall file.text ctx catalog policy.mask g.read p .integer with
  | none => rfl
  | some call =>
    have source : WrittenCallAt file.text ctx catalog policy.mask g p .integer call :=
      (readWrittenCall_iff bound).mp parsed
    have after : call.args.after ≠ 0 := by
      have span := source.bounds bound
      omega
    have checked := source.check_selected_body start bound valid locals summaries completed capture flow inputs
    rw [source.header.result_type] at checked
    have range : (sourceSignature catalog call.header.callee).resultBounds.Bounded := by
      simpa only [parsed, Option.map_some, Option.getD_some, UserCall.parsedCall] using typed.2.1
    have inferred : (callResult file p .integer call).value.term.infer
        (checkAt (expressionActualOps (callerAt ctx)) (callResult file p .integer call).value.entries
          (selectedBodies catalog defs packages capture)) flow =
        some (sourceSignature catalog call.header.callee).resultBounds := by
      change (if (call.entry file p .integer ReadExpression.term).key.kind ≠ .integer then none else
        (checkAt (expressionActualOps (callerAt ctx)) (call.materialize file p .integer).nested
          (selectedBodies catalog defs packages capture) flow (call.entry file p .integer ReadExpression.term).key).bind
            (fun domain => match domain with
              | .integer bounds => Integer.accepted (Integer.checked bounds)
              | _ => none)) = _
      rw [checked]
      simp only [WrittenCall.entry, ne_eq, not_true_eq_false, ↓reduceIte, Option.bind_some,
        Integer.checked, source.header.result.2.1, Bool.false_eq_true, range, Integer.accepted]
    exact (integerResult_read ⟨ctx, catalog, policy.watch⟩ (selectedBodies catalog defs packages capture) flow
      (callResult file p .integer call) (sourceSignature catalog call.header.callee).resultBounds after
      (show 1 ≤ ScalarExpression.maxOperands by decide) inferred).symm

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
