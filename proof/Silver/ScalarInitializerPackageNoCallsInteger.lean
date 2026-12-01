module

public import Silver.ScalarInitializerPackageNoCallsAtom
public import Silver.ScalarExpressionNativeRecursion

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls
open PackageBindings ScalarReadEffects ScalarExpression ScalarExpression.Native ScalarExpression.Native.OutputReader
open ScalarExpression.Precedence

def unobserved (value : ScalarExpression.Result) : FullResult := ⟨value, noReads⟩

/-- The syntax operand read by the inherited package proof, with every field
and the empty effect recovered from the current Read_Atom implementation. -/
theorem atom_original (user array) {text : Source} (valid : ScalarExpression.Native.ValidText text)
    {names : ScalarExpression.Environment} (table : ScalarExpression.ValidEnvironment text names)
    {p first after : Nat} (bound : p ≤ text.length + 1) (mask : validName ⟨1, text⟩ ⟨first, after⟩ = true) :
    AtomSource.evaluate (AtomSource.modelCalls user array) (frame names first after) text p .allElements =
      unobserved (summarize names (atom text p names first after false)) := by
  rw [← atom_correspondence table, atom_branches]
  dsimp only
  unfold atomResult
  dsimp only
  by_cases outside : skip text p = 0 ∨ text.length < skip text p
  · simp only [outside, ↓reduceIte]; rfl
  · simp only [outside, ↓reduceIte]
    by_cases sign : Cursor.byteAt text (skip text p) = 43 ∨ Cursor.byteAt text (skip text p) = 45
    · have unnamed : readReference text (skip text p) = {} :=
        (QualifiedNames.read_skipped text p).trans
          (QualifiedNames.read_absent text p (table_nameAfter_sign_zero sign))
      have noNumber : (ScalarLiteral.read text (skip text p)).after = 0 := by
        apply Classical.byContradiction
        intro parsed
        have digit := table_integer_first_digit (skip_bounds text p bound).2 parsed
        rcases sign with sign | sign <;> simp [sign, ScalarLiteral.digitValue] at digit
      simp [sign, noNumber, unnamed, fullInvalid, unobserved]
    · simp only [sign, ↓reduceIte]
      by_cases number : (ScalarLiteral.read text (skip text p)).after ≠ 0
      · simp [number, fullLiteralResult, unobserved]
      · simp only [number, ↓reduceIte]
        by_cases named : (readReference text (skip text p)).after = 0
        · simp only [named, lookup_after_zero, true_or, ↓reduceIte]; rfl
        · have same : sameName ⟨1, text⟩ ⟨first, after⟩ (head (readReference text (skip text p))) =
              QualifiedNames.masked text (readReference text (skip text p)) first after :=
            mask_eq valid mask named
          rw [same]
          by_cases masked : QualifiedNames.masked text (readReference text (skip text p)) first after = true
          · simp only [named, masked, or_true, ↓reduceIte]; rfl
          · generalize readReference text (skip text p) = r at named masked ⊢
            by_cases missing : ScalarExpression.lookup text names r.first r.after r.qualifierFirst r.qualifierAfter = 0 <;>
              simp [named, masked, missing, unobserved, fullInvalid]

end Silver.ScalarFunctions.Initializers.PackageNoCalls
