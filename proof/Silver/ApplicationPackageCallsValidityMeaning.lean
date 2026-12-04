module

public import Silver.ApplicationPackageCallsValidityNative
public import Silver.PredicateNativeState

@[expose] public section

namespace Silver.ApplicationPackageCalls.ValidityNative
open ApplicationNative Predicate

/-- Bounds supplied by the native Path_Facts and Scalar interval field subtypes.
The flow expression itself supplies all relationships to the declaration table. -/
structure FlowStorage (facts : ActiveFlow) : Prop where
  path : facts.path.Bounded
  intervals : ∀ bounds ∈ facts.values, bounds.Bounded

private theorem stored_range {facts : ActiveFlow} {index : Nat} {bounds : Integer.Interval}
    (found : facts.model.scalars index = some bounds) :
    bounds ∈ facts.values ∧ facts.values.getD (index - 1) .empty = bounds := by
  change ActiveFlow.ranges facts.values index = some bounds at found
  unfold ActiveFlow.ranges at found
  split at found
  · contradiction
  · exact ⟨List.mem_of_getElem? found, by rw [List.getD_eq_getElem?_getD, found]; rfl⟩

private theorem cell_contained (context : ParseContext) (facts : ActiveFlow) (index : Nat)
    (checked : flowCellCheck context facts index = true) :
    let item := ScalarExpression.binding context.scalarNames index
    let current := facts.values.getD (index - 1) Integer.Interval.empty
    ∀ value, current.Contains value →
      (if item.mutable then item.declaredBounds else item.bounds).Contains value := by
  dsimp only
  cases writable : (ScalarExpression.binding context.scalarNames index).mutable with
  | true =>
      simp only [flowCellCheck, writable, ↓reduceIte, Bool.and_eq_true] at checked
      simp only [↓reduceIte]
      intro value within
      exact Integer.Interval.included_sound (by rw [← includedCheck_model]; exact checked.2) within
  | false =>
      simp only [flowCellCheck, writable, Bool.false_eq_true, ↓reduceIte] at checked
      simp only [Bool.false_eq_true, ↓reduceIte]
      split at checked
      · intro value within
        exact Integer.Interval.included_sound (by rwa [← includedCheck_model]) within
      · split at checked
        · intro value within
          exact Integer.Interval.included_sound (by rw [← includedCheck_model]; exact (Bool.and_eq_true_iff.mp checked).2) within
        · have same := of_decide_eq_true checked
          exact fun value within => same ▸ within

/-- Follows the Ada expression on every allocated flow cell. The zero-count
case and initially empty immutable captures use the same proof. -/
theorem flow_import_domain (context : Predicate.Native.Context) (facts : ActiveFlow)
    (storage : FlowStorage facts) (checked : flowValidCheck context.model facts = true) :
    Predicate.Native.ValidFlow context facts := by
  obtain ⟨extent, cells⟩ := (flowValidCheck_meaning _ _).mp checked
  change facts.count = context.scalarNames.length at extent
  refine ⟨storage.path, ⟨extent, ?_⟩, ?_, ?_, ?_⟩
  · intro index positive bounded immutable declared fixed
    have accepted := cells index positive (by simpa only [extent] using bounded)
    simpa [flowCellCheck, Predicate.Native.Context.model, immutable, Nat.not_lt.mpr declared, Int.not_lt.mpr fixed] using accepted
  · intro index bounds found
    exact storage.intervals bounds (stored_range found).1
  · intro index target found
    have active : 0 < index ∧ index ≤ context.scalarNames.length := by
      by_cases active : 0 < index ∧ index ≤ context.scalarNames.length
      · exact active
      · simp [ScalarMetadata.flowBounds, ScalarExpression.ranges, active] at found
    obtain ⟨positive, bounded⟩ := active
    rw [ScalarMetadata.flowBounds_active context.scalarNames index positive bounded] at found
    cases found
    have inside : index - 1 < facts.values.length := by
      change facts.values.length = context.scalarNames.length at extent
      omega
    have get : facts.model.scalars index = some (facts.values.getD (index - 1) Integer.Interval.empty) := by
      change ActiveFlow.ranges facts.values index = _
      rw [ActiveFlow.ranges_inside _ _ positive (by change index ≤ facts.count; simpa only [extent] using bounded),
        List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem inside]
      rfl
    exact ⟨_, get, cell_contained context.model facts index (cells index positive (by simpa only [extent] using bounded))⟩
  · intro index bounds needed found
    have positive : 0 < index := by
      by_cases zero : index = 0
      · simp [zero, ActiveFlow.model] at found
      · exact Nat.pos_of_ne_zero zero
    have inside : index ≤ facts.count := by
      by_cases fits : index ≤ facts.count
      · exact fits
      · have absent : facts.model.scalars index = none := ActiveFlow.ranges_outside facts.values index (Or.inr (Nat.lt_of_not_ge fits))
        exact False.elim (by rw [absent] at found; contradiction)
    have accepted := cells index positive inside
    change flowCellCheck context.model facts index = true at accepted
    rw [← (stored_range found).2]
    cases writable : (ScalarExpression.binding context.scalarNames index).mutable with
    | true =>
      simp only [flowCellCheck, Predicate.Native.Context.model, writable, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at accepted
      exact accepted.1
    | false =>
      rcases needed with mutable | ⟨declared, wide⟩
      · simp only [ScalarExpression.mutability, writable, Bool.and_false, Bool.false_eq_true] at mutable
      · simp only [flowCellCheck, Predicate.Native.Context.model, writable, Bool.false_eq_true, ↓reduceIte,
          Nat.not_lt.mpr declared, wide, Bool.and_eq_true, Bool.not_eq_true'] at accepted
        exact accepted.1

private theorem included_of_contains {value bounds : Integer.Interval}
    (inside : ∀ x, value.Contains x → bounds.Contains x) : includedCheck value bounds = true := by
  rw [includedCheck_model]
  by_cases empty : value.upper < value.lower
  · simp [Integer.Interval.included, Integer.Interval.isEmpty, empty]
  · have ordered := Int.le_of_not_gt empty
    have low := inside value.lower ⟨Int.le_refl _, ordered⟩
    have high := inside value.upper ⟨ordered, Int.le_refl _⟩
    simp only [Integer.Interval.included, Integer.Interval.isEmpty, empty, decide_false, Bool.false_or,
      decide_eq_true_eq]
    exact ⟨low.1, high.2⟩

/-- Every abstractly valid flow also passes the actual per-slot test, including
immutable proper intervals, exact singleton declarations and empty loop ranges. -/
theorem flow_model_accepts (context : Predicate.Native.Context) (facts : ActiveFlow)
    (valid : Predicate.Native.ValidFlow context facts) : flowValidCheck context.model facts = true := by
  have ready := valid.2
  have count := ready.compatible.count
  refine (flowValidCheck_meaning _ _).mpr ⟨count, ?_⟩
  intro index positive active
  have bounded : index ≤ context.scalarNames.length := count ▸ active
  obtain ⟨current, found, inside⟩ := ready.contained index _ (ScalarMetadata.flowBounds_active _ _ positive bounded)
  have get := (stored_range found).2
  subst current
  have incl := included_of_contains inside
  cases writable : (ScalarExpression.binding context.scalarNames index).mutable with
  | true =>
      have mutableSlot : ScalarExpression.mutability context.scalarNames index = true := by
        simp [ScalarExpression.mutability, positive, bounded, writable]
      have live := ready.mutableNonempty index _ mutableSlot found
      simpa [flowCellCheck, Predicate.Native.Context.model, writable] using And.intro live incl
  | false =>
      by_cases lexical : context.declarationCount < index
      · simpa [flowCellCheck, Predicate.Native.Context.model, writable, lexical] using incl
      · have declared := Nat.le_of_not_gt lexical
        by_cases wide : (ScalarExpression.binding context.scalarNames index).bounds.lower <
            (ScalarExpression.binding context.scalarNames index).bounds.upper
        · have live := ready.nonempty index _ (.inr ⟨declared, wide⟩) found
          simpa [flowCellCheck, Predicate.Native.Context.model, writable, lexical, wide] using And.intro live incl
        · have exactCell := ready.compatible.immutable index positive bounded writable declared (Int.le_of_not_gt wide)
          simpa [flowCellCheck, Predicate.Native.Context.model, writable, lexical, wide] using exactCell

theorem flow_import_domain_iff (context : Predicate.Native.Context) (facts : ActiveFlow)
    (storage : FlowStorage facts) :
    flowValidCheck context.model facts = true ↔ Predicate.Native.ValidFlow context facts :=
  ⟨flow_import_domain context facts storage, flow_model_accepts context facts⟩

theorem body_import_domain (text : Source) (context : Predicate.Native.Context) (scan : BodyScan)
    (storage : FlowStorage scan.facts) (checked : bodyValidCheck text context.model scan = true) :
    scan.position ≤ text.length + 1 ∧ scan.target ≤ context.names.length ∧
      Predicate.Native.ValidFlow context scan.facts := by
  obtain ⟨position, target, flow⟩ := (bodyValidCheck_meaning _ _ _).mp checked
  exact ⟨position, target, flow_import_domain context scan.facts storage flow⟩

end Silver.ApplicationPackageCalls.ValidityNative
