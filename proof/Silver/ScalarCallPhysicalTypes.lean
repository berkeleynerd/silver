module

public import Silver.ScalarCallPhysicalSourceInteger

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
open Predicate ScalarExpression ScalarExpression.Native OutputReader TailContracts ScalarReadEffects

private theorem signature_bounds {a : Workers.Inputs} (valid : a.valid) (callee : Callee) :
    (sourceSignature a.catalog callee).resultBounds.Bounded := by
  cases callee with
  | localFunction slot =>
    change ((a.catalog.locals.items.getD (slot - 1) FunctionBindings.emptySignature).resultBounds).Bounded
    rw [List.getD_eq_getElem?_getD]
    by_cases inside : slot - 1 < a.catalog.locals.items.length
    · rw [List.getElem?_eq_getElem inside, Option.getD_some]
      obtain ⟨_, _, _, _, _, bounds, _⟩ := valid.2.2.1.2.2.2 _ (List.getElem_mem inside)
      exact bounds
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact Integer.Interval.empty_bounded
  | packageFunction slot =>
    change ((a.catalog.library.routines.getD (slot - 1) {}).resultBounds).Bounded
    rw [List.getD_eq_getElem?_getD]
    by_cases inside : slot - 1 < a.catalog.library.routines.length
    · rw [List.getElem?_eq_getElem inside, Option.getD_some]
      obtain ⟨_, _, _, _, _, _, _, _, _, _, routines, _⟩ := valid.2.2.2.2.2.2.2.1
      obtain ⟨_, _, _, _, _, _, _, _, _, _, bounds, _⟩ := routines _ (List.getElem_mem inside)
      exact bounds
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact Integer.Interval.empty_bounded

/-- The original Call_Value result has the Ada Expression_Result subtype for
each local or package selection, including failure. Its input cursor and read
mask have their native types before the call. -/
theorem user_returned_typed {a : Workers.Inputs} (valid : a.valid) (callee : Callee)
    (kind : FunctionBindings.ScalarKind) (input : NativeInput.Result)
    (cursor : input.after ≤ a.text.length + 1) (reads : input.reads.Canonical) :
    (UserCall.returned a.catalog a.policy.watch callee kind input).Typed := by
  unfold UserCall.returned
  rw [OutputReadEffects.call_denotation]
  dsimp only
  split
  · exact ⟨invalid_type, noReads_canonical⟩
  · have extent : a.text.length ≤ 4096 := valid.1.2
    refine ⟨⟨by change input.after ≤ 4097; omega, signature_bounds valid callee, (by decide : 1 ≤ maxOperands)⟩, ?_⟩
    cases callee with
    | localFunction _ => exact reads
    | packageFunction _ => exact unionReads_canonical _ _

/-- The selected scalar atom copies a normalized interval from the original
binding or its physical flow cell. A partial no-user-calls flow may end before
the selected index; both alternatives have the Ada interval subtype. -/
theorem scalar_atom_typed {text ctx frame} (domain : FrameDomain text ctx frame)
    (user : FlatReader.UserCall) (array : AtomSource.Frame → Source → Nat → Nat → FullResult)
    (p : Nat) (l : AtomSource.Locals) (mode : ArrayReadMode) (literal : ScalarLiteral.Result)
    (cursor : l.reference.after ≤ text.length + 1) (positive : 0 < l.index) (active : l.index ≤ frame.names.length) :
    (AtomSource.Value.scalar.eval (AtomSource.modelCalls user array) frame text p l mode literal).Typed := by
  obtain ⟨_, textValid, names, _, _, _, _, _, _, _, _, _, flow, _⟩ := domain
  have base := binding_bounded names positive active
  have selected : (FlowReader.bindingAt frame.names frame.facts frame.declarationCount l.index).bounds.Bounded := by
    unfold FlowReader.bindingAt
    split
    · rename_i present
      have inside : l.index - 1 < frame.facts.values.length := by
        change l.index ≤ frame.facts.values.length at present
        omega
      have fromFlow := flow l.index frame.facts.values[l.index - 1] (by
        simp [ActiveFlow.model, ActiveFlow.ranges, Nat.ne_of_gt positive, List.getElem?_eq_getElem inside])
      unfold ScalarMetadata.readingBinding
      split
      · simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some] using fromFlow
      · exact base
    · exact base
  have extent : text.length ≤ 4096 := textValid.2
  refine ⟨⟨by change l.reference.after ≤ 4097; omega, Integer.Interval.normalize_bounded selected, (by decide : 1 ≤ maxOperands)⟩, ?_⟩
  change (OutputReadEffects.bindingBody.eval OutputReadEffects.modelCalls _).Canonical
  rw [OutputReadEffects.binding_denotation]
  dsimp only
  split
  · simp [ReadEffect.Canonical, PackageBindings.emptyStateSet]
  · simp only [OutputReadEffects.modelCalls, objectRead]
    split
    · exact noReads_canonical
    · split <;> simp [ReadEffect.Canonical, PackageBindings.emptyStateSet]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
