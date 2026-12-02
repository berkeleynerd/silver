module

public import Silver.ScalarCallIntegerFullResult
public import Silver.ScalarOutputIntegerPhases
public import Silver.ScalarCallMixedInteger

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Compose Predicate ScalarExpression ScalarExpression.Native
open ScalarExpression.Precedence (Level levelTokenEnd levelTokenEnd_eq operatorAfter)

theorem result_cursor (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (v : Parsed IntegerOperand) :
    integerResult origin bodies flow (some v) = fullInvalid ∨
      (integerResult origin bodies flow (some v)).after = v.after := by
  simp only [integerResult]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem full_binary_invalid_left (right : FullResult) (code : Nat) :
    fullBinaryResult fullInvalid right code = fullInvalid := by
  simp [fullBinaryResult, binaryResult, fullInvalid, invalid]

theorem full_binary_invalid_right (left : FullResult) (code : Nat) :
    fullBinaryResult left fullInvalid code = fullInvalid := by
  simp [fullBinaryResult, binaryResult, fullInvalid, invalid]

theorem tail_invalid (text : Source) (level : Level) (right : Nat → FullResult) :
    OutputReader.tail text level right fullInvalid = fullInvalid := by
  rw [OutputReader.tail]
  simp [OutputReader.fold, fullInvalid, invalid]

/-- The independent token grammar selects precisely the native operator byte,
including either case of the complete mod/rem keywords. -/
theorem operator_code {text : Source} {p after : Nat}
    (token : BinaryTokenAt text p after) :
    binaryCode (integerOperator text p after) = lowercase (Cursor.byteAt text p) := by
  cases token with
  | symbol _ _ operators =>
    rcases operators with eq | eq | eq <;>
      simp [integerOperator, binaryCode, eq, lowercase]
  | divide _ _ slash _ => simp [integerOperator, binaryCode, slash, lowercase]
  | word positive named spelling =>
    have bounds := Named.identifier_bounds named
    have modEq := Named.nameIs_iff text p after ("mod".toList.map Char.toNat)
      (by omega) (by omega) bounds.2.2.2
    have remEq := Named.nameIs_iff text p after ("rem".toList.map Char.toNat)
      (by omega) (by omega) bounds.2.2.2
    rcases spelling with spelling | spelling
    · have matched := modEq.mpr spelling
      have chars := matched
      simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at chars
      have first := chars.2 ⟨0, by decide⟩
      have byte : lowercase (Cursor.byteAt text p) = 109 := by simpa using first
      have excluded : Cursor.byteAt text p ≠ 43 ∧ Cursor.byteAt text p ≠ 45 ∧
          Cursor.byteAt text p ≠ 42 ∧ Cursor.byteAt text p ≠ 47 := by
        simp only [lowercase] at byte
        split at byte <;> omega
      change Named.nameIs text p after [109, 111, 100] = true at matched
      simp [integerOperator, excluded, matched, binaryCode, byte]
    · have matched := remEq.mpr spelling
      have chars := matched
      simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at chars
      have first := chars.2 ⟨0, by decide⟩
      have byte : lowercase (Cursor.byteAt text p) = 114 := by simpa using first
      have excluded : Cursor.byteAt text p ≠ 43 ∧ Cursor.byteAt text p ≠ 45 ∧
          Cursor.byteAt text p ≠ 42 ∧ Cursor.byteAt text p ≠ 47 := by
        simp only [lowercase] at byte
        split at byte <;> omega
      have noMod : Named.nameIs text p after ("mod".toList.map Char.toNat) = false := by
        apply Bool.eq_false_iff.mpr
        intro yes
        have equal := modEq.mp yes
        rw [spelling] at equal
        contradiction
      change Named.nameIs text p after [109, 111, 100] = false at noMod
      simp [integerOperator, excluded, noMod, binaryCode, byte]

variable {file : OriginalFile} (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
variable {level : Level} (operand : Grammar file.prefixBytes IntegerOperand)
variable (original : operand.Original (callerAt origin.names) ExpressionActual.integer)

theorem result_bounded :
    ∀ q, q ≤ file.prefixBytes.length + 1 →
      (integerResult origin bodies flow (operand.read q)).after ≤ file.prefixBytes.length + 1 := by
  intro q bounded
  cases read : operand.read q with
  | none => exact Nat.zero_le _
  | some v =>
    obtain failed | same := result_cursor origin bodies flow v
    · rw [failed]; exact Nat.zero_le _
    · rw [same]
      exact (operand.bounds bounded ((operand.recognizes bounded).mp read)).2

include original in
/-- Rejection remains rejection even though the syntax reader continues to
collect the original source tree after a failed arithmetic subexpression. -/
theorem rejected_tail {p : Nat} (left : Parsed IntegerOperand)
    (started : file.first ≤ p) (advance : p < left.after)
    (bounded : left.after ≤ file.prefixBytes.length + 1)
    (source : Facts file (callerAt origin.names) ExpressionActual.integer p left)
    (rejected : integerResult origin bodies flow (some left) = fullInvalid) :
    integerResult origin bodies flow
      (readTail (integerOperators file.prefixBytes level) operand IntegerOperand.binary left) = fullInvalid := by
  rw [readTail]
  by_cases present : operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level = 0
  · simpa only [integerOperators, present, ↓reduceIte] using rejected
  · simp only [integerOperators, present, ↓reduceIte]
    have token := ScalarExpression.Precedence.operatorAfter_sound present
    have extent := binaryToken_bounds token.terminal
    have trivia := skip_bounds file.prefixBytes left.after bounded
    cases rightEq : operand.read (operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level) with
    | none => rfl
    | some right =>
      simp only [Bind.bind, Option.bind]
      have parsed := (operand.recognizes extent.2.2).mp rightEq
      have span := operand.bounds extent.2.2 parsed
      have rightSource := original (by omega) extent.2.2 parsed
      have fusion := binary_projection origin bodies flow
        (integerOperator file.prefixBytes (skip file.prefixBytes left.after) (operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level))
        left right (by omega) (by omega) (by omega) source rightSource
      rw [rejected, full_binary_invalid_left] at fusion
      have combined : Facts file (callerAt origin.names) ExpressionActual.integer p
          (left.binary (IntegerOperand.binary (integerOperator file.prefixBytes (skip file.prefixBytes left.after)
            (operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level))) right) :=
        binary_facts source rightSource (Nat.le_of_lt advance) (by omega)
          (Nat.le_of_lt span.1) (fun _ _ => trivial) (fun _ h => List.mem_append.mp h)
      have progress : file.prefixBytes.length + 1 - right.after < file.prefixBytes.length + 1 - left.after := by omega
      simp only [progress, ↓reduceDIte]
      exact rejected_tail _ started (by change p < right.after; omega)
        span.2 combined fusion.symm
termination_by file.prefixBytes.length + 1 - left.after
decreasing_by assumption

include original in
theorem tail_projection {p : Nat} (left : Parsed IntegerOperand)
    (started : file.first ≤ p) (advance : p < left.after)
    (bounded : left.after ≤ file.prefixBytes.length + 1)
    (source : Facts file (callerAt origin.names) ExpressionActual.integer p left) :
    OutputReader.tail file.prefixBytes level (fun q => integerResult origin bodies flow (operand.read q))
        (integerResult origin bodies flow (some left)) =
      integerResult origin bodies flow
        (readTail (integerOperators file.prefixBytes level) operand IntegerOperand.binary left) := by
  obtain rejected | same := result_cursor origin bodies flow left
  · rw [rejected, tail_invalid, rejected_tail origin bodies flow operand original left started advance bounded source rejected]
  · rw [OutputReader.tail_equation (result_bounded origin bodies flow operand) (same ▸ bounded), readTail]
    dsimp only
    by_cases stop : operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level = 0
    · simp [OutputReader.fold, levelTokenEnd_eq, same, show left.after ≠ 0 by omega, integerOperators, stop]
    · have token := ScalarExpression.Precedence.operatorAfter_sound stop
      have extent := binaryToken_bounds token.terminal
      have trivia := skip_bounds file.prefixBytes left.after bounded
      simp only [integerOperators, stop, ↓reduceIte]
      cases rightEq : operand.read (operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level) with
      | none =>
        have step : OutputReader.fold file.prefixBytes level
            (fun q => integerResult origin bodies flow (operand.read q))
            (integerResult origin bodies flow (some left)) = fullInvalid := by
          simp only [OutputReader.fold, levelTokenEnd_eq, same, show left.after ≠ 0 by omega,
            stop, ↓reduceIte, rightEq, show integerResult origin bodies flow none = fullInvalid from rfl,
            full_binary_invalid_right]
        rw [step]
        simp only [show fullInvalid.after = 0 from rfl, Nat.zero_le, ↓reduceIte]
        rfl
      | some right =>
        have parsed := (operand.recognizes extent.2.2).mp rightEq
        have span := operand.bounds extent.2.2 parsed
        have rightSource := original (by omega) extent.2.2 parsed
        let combined := left.binary (IntegerOperand.binary (integerOperator file.prefixBytes (skip file.prefixBytes left.after) (operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level))) right
        have combinedAfter : combined.after = right.after := rfl
        have combinedSource : Facts file (callerAt origin.names) ExpressionActual.integer p combined :=
          binary_facts source rightSource (Nat.le_of_lt advance) (by omega) (Nat.le_of_lt span.1)
            (fun _ _ => trivial) (fun _ h => List.mem_append.mp h)
        have fusion := binary_projection origin bodies flow
          (integerOperator file.prefixBytes (skip file.prefixBytes left.after) (operatorAfter file.prefixBytes (skip file.prefixBytes left.after) level))
          left right (by omega) (by omega) (by omega) source rightSource
        have step : OutputReader.fold file.prefixBytes level
            (fun q => integerResult origin bodies flow (operand.read q))
            (integerResult origin bodies flow (some left)) = integerResult origin bodies flow (some combined) := by
          simpa only [OutputReader.fold, levelTokenEnd_eq, same, show left.after ≠ 0 by omega,
            stop, ↓reduceIte, rightEq, operator_code token.terminal] using fusion
        rw [step, same]
        have progress : file.prefixBytes.length + 1 - right.after < file.prefixBytes.length + 1 - left.after := by omega
        simp only [Bind.bind, Option.bind, progress, ↓reduceDIte]
        obtain bad | cursor := result_cursor origin bodies flow combined
        · rw [bad]
          simp only [show fullInvalid.after = 0 from rfl, Nat.zero_le, ↓reduceIte]
          exact (rejected_tail (level := level) origin bodies flow operand original combined started
            (by rw [combinedAfter]; omega) (by rw [combinedAfter]; exact span.2) combinedSource bad).symm
        · simp only [cursor, combinedAfter, show ¬ right.after ≤ left.after by omega, ↓reduceIte]
          exact tail_projection combined started (by rw [combinedAfter]; omega)
            (by rw [combinedAfter]; exact span.2) combinedSource
termination_by file.prefixBytes.length + 1 - left.after
decreasing_by assumption

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
