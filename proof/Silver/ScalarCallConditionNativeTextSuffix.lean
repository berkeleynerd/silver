module

public import Silver.ScalarCallConditionNativeCharacter
public import Silver.ScalarOutputCharacterSuffix

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Predicate ScalarReadEffects

private theorem comparison_bounds {text : Source} {p : Nat} (bound : p ≤ text.length + 1)
    (present : (comparisonAt text p).after ≠ 0) :
    p < (comparisonAt text p).after ∧ (comparisonAt text p).after ≤ text.length + 1 := by
  have read : (comparisons text).read p = some ((comparisonAt text p).after, (comparisonAt text p).operator) := by
    rw [comparisons_eq, ite_eq_right present]
  exact (comparisons text).bounds bound (((comparisons text).recognizes bound).mp read)

/-- The two String reads use only bounded cursors in the current suffix.
Their native return contract establishes the domain of the second read. -/
theorem string_relation_suffix (frame : Frame) (facts : ActiveFlow) (p : Nat)
    (actual reference : Frame → Nat → ActiveFlow → NativeText.Result)
    (within : p ≤ frame.text.length + 1)
    (same : ∀ q, p ≤ q → q ≤ frame.text.length + 1 → actual frame q facts = reference frame q facts)
    (extent : (reference frame p facts).after = 0 ∨
      (p < (reference frame p facts).after ∧ (reference frame p facts).after ≤ frame.text.length + 1)) :
    stringBody.eval actual frame p facts = stringBody.eval reference frame p facts := by
  simp only [StringRelationBody.eval, stringBody, ModelPosition.eval, same p (Nat.le_refl _) within]
  by_cases present : (reference frame p facts).after = 0
  · simp only [present, ↓reduceIte]
  · simp only [present, ↓reduceIte]
    have left := extent.resolve_left present
    by_cases token : (comparisonAt frame.text (reference frame p facts).after).after = 0 ∨
        ((comparisonAt frame.text (reference frame p facts).after).operator ≠ .eq ∧
         (comparisonAt frame.text (reference frame p facts).after).operator ≠ .ne)
    · simp only [token, ↓reduceIte]
    · simp only [token, ↓reduceIte]
      have right := comparison_bounds left.2 (fun h => token (Or.inl h))
      simp only [same _ (by omega) right.2]
      split <;> simp_all <;> grind

/-- Character comparisons preserve the complete read masks when only the
Integer callback changes to an equal reader on the bounded source suffix. -/
theorem character_relation_suffix (text : Source) (ctx : ParseContext) (facts : ActiveFlow) (p : Nat)
    (actual reference : Nat → ScalarExpression.Native.FullResult)
    (within : p ≤ text.length + 1)
    (same : NativeText.IntegerSuffix text p actual reference)
    (advances : NativeText.IntegerAdvances text p reference)
    (extent : (NativeText.CharacterAtom.read text ctx reference p).after = 0 ∨
      (p < (NativeText.CharacterAtom.read text ctx reference p).after ∧
        (NativeText.CharacterAtom.read text ctx reference p).after ≤ text.length + 1)) :
    characterBody.fromReader text (NativeText.CharacterAtom.read text ctx actual) p facts =
      characterBody.fromReader text (NativeText.CharacterAtom.read text ctx reference) p facts := by
  have first := NativeText.CharacterAtom.read_suffix text ctx p p actual reference (Nat.le_refl _) within same advances
  simp only [CharacterBody.fromReader, characterBody, ModelPosition.eval, first]
  by_cases absent : (NativeText.CharacterAtom.read text ctx reference p).after = 0
  · simp only [absent, true_or, ↓reduceIte]
  · have left := extent.resolve_left absent
    by_cases noOp : (comparisonAt text (NativeText.CharacterAtom.read text ctx reference p).after).after = 0
    · simp only [noOp, ↓reduceIte]
    · have right := comparison_bounds left.2 noOp
      simp only [NativeText.CharacterAtom.read_suffix text ctx _ p actual reference (by omega) right.2 same advances]
      split <;> simp_all

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
