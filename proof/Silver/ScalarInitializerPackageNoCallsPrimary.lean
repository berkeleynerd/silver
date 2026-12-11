module

public import Silver.ScalarInitializerPackageNoCallsFlags
public import Silver.ScalarCallReachedValidity

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open Occurrence Occurrence.Mixed Compose Predicate

private theorem flag_outcomes {text : Source} {c : ParseContext} {p cond after}
    (source : BooleanAtomAt text c p cond after) (model : ActiveFlow → Flow) (bodies : Bodies) (facts : ActiveFlow) :
    opaqueOutcomes c model bodies facts (inheritedCondition after cond) = some (facts, facts) := by
  have checked : cond.checkBounds (callerAt c).shape (callerAt c).analysis (model facts) (callerAt c).booleans = true := by
    cases source with
    | name ref slot => exact Bool.or_eq_true_iff.mpr (Or.inr (BooleanBindings.lookup_initialized slot))
    | literal => rfl
  simp [opaqueOutcomes, inheritedCondition, BooleanOperand.analyze, checked]

/-- Recover the cursor and both original outcomes from the physical Boolean
object/literal leaf. Every successful binding is initialized in the caller. -/
theorem reached_flags (file : OriginalFile) (c : ParseContext) (rows : BareFlags c.booleanNames)
    (arrays : c.arrayNames = []) (mode args indices model bodies facts p) (mask : PackageBindings.NameSpan := {}) :
    ((reachedFlags file c noFunctions mask mode args indices model bodies).read facts p).map ConditionReading.result =
      if maskedOperand file.prefixBytes p mask (booleanAtomAfter file.prefixBytes c p) = 0 then none
      else some ⟨booleanAtomAfter file.prefixBytes c p, facts, facts⟩ := by
  rw [maskedOperand_eq]
  simp only [reachedFlags, checkedRelations, flag_leaves_mask file c rows arrays]
  change _ = (if (if PackageBindings.sameName file.text (operandName file.prefixBytes p) mask then 0
    else booleanAtomAfter file.prefixBytes c p) = 0 then none else _)
  by_cases masked : PackageBindings.sameName file.text (operandName file.prefixBytes p) mask = true
  · simp [masked]
  simp only [masked, Bool.false_eq_true, ↓reduceIte]
  by_cases found : booleanAtomAfter file.prefixBytes c p ≠ 0
  · have original := (booleanAtom_sound found).1.choose_spec
    have parsed : (ordinaryFlags file.prefixBytes c).read p =
        some (inheritedCondition (booleanAtomAfter file.prefixBytes c p) (booleanAtom_sound found).1.choose) := dite_eq_left found
    rw [parsed, ite_eq_right found]
    simp only [Bind.bind, Option.bind_some, flag_outcomes original model bodies facts]
    rfl
  · have parsed : (ordinaryFlags file.prefixBytes c).read p = none := dite_eq_right found
    rw [parsed, ite_eq_left (Classical.not_not.mp found)]
    rfl

private theorem no_array (text : Source) (c : ParseContext) (arrays : c.arrayNames = []) (p : Nat) (facts : ActiveFlow) :
    booleanArrayAfter text c p facts = 0 := by
  simp [booleanArrayAfter, arrays, ArrayBindings.lookup, ArrayBindings.lookupFrom]

/-- At a non-group cursor, the native fallback and the inherited parser
return the same complete condition result, including invalidated failure
flows and the two distinct argument-validity outcomes when enabled. -/
theorem primary_atom (file : OriginalFile) (c : ParseContext) (rows : BareFlags c.booleanNames)
    (arrays : c.arrayNames = []) (mode args indices model bodies facts p initials)
    (mask : PackageBindings.NameSpan)
    (positive : p ≠ 0) (ungrouped : fixedAfter file.prefixBytes p "(" false = 0) :
    ((((reachedFlags file c noFunctions mask mode args indices model bodies).fallback
      (validityPrimary file.prefixBytes c mask)).read facts p).map ConditionReading.result).getD (invalidCondition facts) =
      readPrimary file.prefixBytes c p facts initials mask := by
  have leaf := reached_flags file c rows arrays mode args indices model bodies facts p mask
  rw [readPrimary]
  simp only [positive, ungrouped, no_array _ _ arrays, maskedOperand_zero, ne_eq, not_true_eq_false, ↓reduceIte]
  unfold ConditionGrammar.fallback
  dsimp only
  cases observed : (reachedFlags file c noFunctions mask mode args indices model bodies).read facts p with
  | none =>
    rw [observed] at leaf
    by_cases found : maskedOperand file.prefixBytes p mask (booleanAtomAfter file.prefixBytes c p) = 0
    · simp only [found, not_true_eq_false, ↓reduceIte]
      by_cases has : c.argumentEffectsAllowed = true
      · change _ = if !c.argumentEffectsAllowed then invalidCondition facts else
          if validityAfter file.prefixBytes c p mask = 0 then invalidCondition facts
          else (validityReading facts (validityAfter file.prefixBytes c p mask)).result
        by_cases valid : validityAfter file.prefixBytes c p mask = 0 <;>
          simp [validityPrimary, positive, has, valid]
      · simp [validityPrimary, Bool.eq_false_iff.mpr has]
    · simp [found] at leaf
  | some r =>
    rw [observed] at leaf
    by_cases found : maskedOperand file.prefixBytes p mask (booleanAtomAfter file.prefixBytes c p) = 0
    · simp [found] at leaf
    · simpa [found] using Option.some.inj (by simpa only [Option.map_some, found, ↓reduceIte] using leaf)

end Silver.ScalarFunctions.Initializers.PackageNoCalls
