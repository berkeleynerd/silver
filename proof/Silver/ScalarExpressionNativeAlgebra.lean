module

public import Silver.ScalarExpressionNativeModel

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option linter.unusedSimpArgs false

theorem unary_correspondence (names : Environment) (parsed : Option Parsed) (negative : Bool) :
    unaryResult (summarize names parsed) negative =
      summarize names (parsed.map fun value => unary value negative) := by
  simpa only [scalar_summary] using sign_result_summary (ranges names) names parsed negative

theorem binary_correspondence (names : Environment) (left right : Parsed) (operator : Nat)
    (leftPositive : left.after ≠ 0) (rightPositive : right.after ≠ 0) :
    binaryResult (summarize names (some left)) (summarize names (some right)) operator =
      summarize names (binary left right operator) := by
  simpa only [scalar_summary] using binary_result_summary (ranges names) names left right operator leftPositive rightPositive

theorem checked_bounded_normalize {bounds : Integer.Interval} (bounded : bounds.Bounded) :
    Integer.checked bounds = ⟨true, bounds.normalize⟩ := by
  simp [Integer.checked, Integer.Interval.normalize, bounded]
  split <;> rfl

theorem binding_mem {names : Environment} {index : Nat} (positive : 0 < index)
    (bound : index ≤ names.length) : binding names index ∈ names := by
  have within : index - 1 < names.length := by omega
  simp only [binding, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem within, Option.getD_some]
  exact List.getElem_mem within

theorem binding_bounded {text : Source} {names : Environment} {index : Nat}
    (valid : ValidEnvironment text names) (positive : 0 < index) (bound : index ≤ names.length) :
    (binding names index).bounds.Bounded := (valid.2 _ (binding_mem positive bound)).2.2.2.1

theorem atom_correspondence {text : Source} {names : Environment} (valid : ValidEnvironment text names)
    (position maskFirst maskAfter : Nat) (allowSign : Bool) :
    atomResult text position names maskFirst maskAfter allowSign =
      summarize names (atom text position names maskFirst maskAfter allowSign) := by
  unfold atomResult atom
  dsimp only
  split
  · rfl
  · split
    · split
      · rfl
      · exact literal_correspondence ..
    · split
      · exact literal_correspondence ..
      · split
        · rfl
        · rename_i nameGood
          let reference := readReference text (skip text position)
          have positive : 0 < lookup text names reference.first reference.after
              reference.qualifierFirst reference.qualifierAfter := by
            dsimp only [reference]
            omega
          have lookupBound := lookup_bound text names reference.first reference.after
            reference.qualifierFirst reference.qualifierAfter
          have bounded := binding_bounded valid positive lookupBound
          have afterPositive : reference.after ≠ 0 := by
            intro zero
            have zeroLookup := lookup_invalid text names reference.first reference.after
              reference.qualifierFirst reference.qualifierAfter (Or.inr (by omega))
            omega
          dsimp only [reference] at positive lookupBound bounded afterPositive
          simp only [summarize, afterPositive, leaves, maxOperands,
            show ¬ 64 < 1 by decide, false_or, ↓reduceIte, Integer.Expr.infer,
            ranges, positive, lookup_bound, and_self, Option.bind_some,
            Integer.accepted, checked_bounded_normalize bounded, isStatic]

end Silver.ScalarExpression.Native
