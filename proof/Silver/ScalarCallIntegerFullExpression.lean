module

public import Silver.ScalarCallIntegerFullPhases

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Compose Predicate ScalarExpression ScalarExpression.Native ScalarReadEffects
open ScalarExpression.Precedence (AtLevel)

variable (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)

theorem minimum_projection (number : ScalarLiteral.Result)
    (present : number.after ≠ 0) (magnitude : number.value = ScalarLiteral.maxMagnitude) :
    fullLiteralResult number true = integerResult origin bodies flow (some (minimum number.after)) := by
  simp [fullLiteralResult, literalResult, minimum, integerResult, present, magnitude,
    IntegerOperand.readCount, IntegerOperand.sourceStatic, IntegerOperand.infer,
    Integer.Expr.infer, Integer.accepted, leaves, isStatic, maxOperands,
    ReadEffects.complete, ReadEffects.actual, ReadEffects.integer, ReadEffects.integerExisting,
    ReadEffects.collect, collectReads, unionReads_empty_right noReads noReads_canonical,
    Integer.checked, Integer.Interval.singleton, Integer.Interval.Bounded, Integer.Interval.isEmpty,
    signedValue, ScalarLiteral.maxMagnitude, Integer.InRange, Integer.minValue, Integer.maxValue]

variable {file : OriginalFile}

theorem signed_projection (primary : Grammar file.prefixBytes IntegerOperand)
    (original : primary.Original (callerAt origin.names) ExpressionActual.integer)
    {p : Nat} (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (sign : Bool) :
    OutputReader.signedTerm file.prefixBytes (fun q => integerResult origin bodies flow (primary.read q)) p sign =
      integerResult origin bodies flow ((signedTerms (terms primary) sign).read p) := by
  unfold OutputReader.signedTerm signedTerms
  dsimp only
  split
  · rfl
  · rename_i valid
    have trivia := skip_bounds file.prefixBytes p bounded
    split
    · exact term_projection origin bodies flow primary original (by omega) trivia.2
    · rename_i isSign
      split
      · rfl
      · have start := skip_bounds file.prefixBytes (skip file.prefixBytes p + 1) (by omega)
        simp only [directMinimum, ScalarExpression.Precedence.levelTokenEnd_eq]
        split
        · rename_i smallest
          exact minimum_projection origin bodies flow _ smallest.2.1 smallest.2.2.1
        · rw [term_projection origin bodies flow primary original (by omega) start.2]
          have operator : AtLevel file.prefixBytes (skip file.prefixBytes p) .adding := Classical.not_not.mp isSign
          rcases operator with plus | minus
          · simpa only [signOperator, plus, Nat.reduceEqDiff, ↓reduceIte, unaryCode] using
              unary_option origin bodies flow .positive ((terms primary).read (skip file.prefixBytes (skip file.prefixBytes p + 1)))
          · simpa only [signOperator, minus, ↓reduceIte, unaryCode] using
              unary_option origin bodies flow .negative ((terms primary).read (skip file.prefixBytes (skip file.prefixBytes p + 1)))

theorem expression_projection (primary : Grammar file.prefixBytes IntegerOperand)
    (original : primary.Original (callerAt origin.names) ExpressionActual.integer)
    {p : Nat} (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (sign : Bool) :
    OutputReader.expression file.prefixBytes (fun q => integerResult origin bodies flow (primary.read q)) p sign =
      integerResult origin bodies flow ((integers primary sign).read p) := by
  unfold OutputReader.expression integers chain
  rw [signed_projection origin bodies flow primary original started bounded sign]
  dsimp only
  cases read : (signedTerms (terms primary) sign).read p with
  | none => rfl
  | some head =>
    have parsed := ((signedTerms (terms primary) sign).recognizes bounded).mp read
    have span := (signedTerms (terms primary) sign).bounds bounded parsed
    have source := signedTerms_original (terms_original original) sign started bounded parsed
    have fusion := tail_projection (level := .adding) origin bodies flow (terms primary) (terms_original original)
      head started span.1 span.2 source
    obtain rejected | cursor := result_cursor origin bodies flow head
    · simp only [rejected, show fullInvalid.after = 0 from rfl, ↓reduceIte, Option.bind_some]
      exact (rejected_tail (level := .adding) origin bodies flow (terms primary) (terms_original original) head started span.1 span.2 source rejected).symm
    · simp only [cursor, show head.after ≠ 0 by omega, ↓reduceIte, Option.bind_some]
      have agree : ∀ q, file.first ≤ q → q ≤ file.prefixBytes.length + 1 →
          (integerResult origin bodies flow ((terms primary).read q)) =
            OutputReader.term file.prefixBytes (fun r => integerResult origin bodies flow (primary.read r)) q := by
        intro q first last
        exact (term_projection origin bodies flow primary original first last).symm
      have same := tail_right_congr agree (result_bounded origin bodies flow (terms primary))
        .adding (integerResult origin bodies flow (some head)) (by rw [cursor]; omega) (by rw [cursor]; exact span.2)
      rw [← same]
      exact fusion

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
