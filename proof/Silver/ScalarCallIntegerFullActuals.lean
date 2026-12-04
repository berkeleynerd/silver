module

public import Silver.ScalarCallIntegerFullFunction
public import Silver.ScalarCallConditionNativeActuals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Predicate ScalarExpression.Native

/-- Read_Function_Input observes only its selected scalar reader at the
actual's cursor. Array selection and masking stay in the original calls. -/
theorem input_scalars_at (original : NativeInput.Calls)
    (integers : Nat → FullResult)
    (booleans : Nat → ConditionResult × ScalarReadEffects.ReadEffect)
    (formal : FunctionBindings.Formal) (q : Nat)
    (integer : integers q = original.integer q)
    (boolean : booleans q = original.boolean q) :
    NativeInput.implementation.eval {original with integer := integers, boolean := booleans} formal q =
      NativeInput.implementation.eval original formal q := by
  simp only [NativeInput.implementation, NativeInput.Body.eval, NativeInput.Branch.eval, integer, boolean]

/-- The complete Integer-call projection needs agreement only at the actual
payloads' strictly later source cursors. This is the induction boundary when
Boolean actuals themselves contain Integer expressions. -/
theorem function_from_suffix {file : OriginalFile} {ctx : ParseContext}
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (flow : Flow)
    {defs packages} (capture : ScalarFunctions.Frame)
    (locals : catalogSignatures catalog.locals ctx.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (completed : catalog.library.completed ≤ catalog.library.routines.length)
    (g : InputGrammar file.prefixBytes ReadExpression)
    (read : FunctionBindings.Formal → Nat → NativeInput.Result)
    {p : Nat}
    (children : ∀ formal q, p < q → q ≤ file.prefixBytes.length + 1 →
      read formal q = NativeInput.projected ⟨ctx, catalog, policy.watch⟩ (g.read formal q))
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (typed : ResultType (UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .integer read).toResult)
    (inputs : ∀ f q v, p < q → q ≤ file.prefixBytes.length + 1 → g.At f q v →
      PayloadFacts file (callerAt ctx) q v ∧ v.value.term.check (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) v.value.nested (selectedBodies catalog defs packages capture))
        flow (formalType f ctx.arrayTypes) = true) :
    UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .integer read =
      integerResult ⟨ctx, catalog, policy.watch⟩ (selectedBodies catalog defs packages capture) flow
        ((readWrittenCall file.text ctx catalog policy.mask g.read p .integer).map (callResult file p .integer)) := by
  let reference : FunctionBindings.Formal → Nat → NativeInput.Result :=
    fun formal q => NativeInput.projected ⟨ctx, catalog, policy.watch⟩ (g.read formal q)
  have equal := UserCall.input_suffix ctx catalog policy.mask policy.watch g .integer
    (read := read) (reference := reference) (fun _ _ _ => rfl) children bound
  have typedReference : ResultType
      (UserCall.implementation.eval file ctx catalog policy.mask policy.watch p .integer reference).toResult := by
    rw [← equal]
    exact typed
  exact equal.trans (function_projection catalog policy flow capture locals summaries completed g reference
    (fun _ _ _ => rfl) start bound valid typedReference inputs)

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
