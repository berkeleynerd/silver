module

public import Silver.ScalarPrecedenceResults
public import Silver.ScalarPrecedenceOperator

@[expose] public section

/-! Result-level addition and multiplication folds. The right operand and its
source syntax may be supplied by any of the scalar or array readers. -/
namespace Silver.ScalarExpression.Native
open Precedence

def foldStep (text : Source) (level : Level) (right : Nat → Result) (value : Result) : Result :=
  let operator := skip text value.after
  let after := levelTokenEnd text operator level
  if value.after = 0 then invalid
  else if after = 0 then value
  else binaryResult value (right after) (lowercase (Cursor.byteAt text operator))

theorem foldStep_bound {text : Source} {level : Level} {right : Nat → Result}
    (rightBound : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    {value : Result} (bounded : value.after ≤ text.length + 1) :
    (foldStep text level right value).after ≤ text.length + 1 := by
  simp only [foldStep, levelTokenEnd_eq]
  split
  · exact Nat.zero_le _
  split
  · exact bounded
  · rename_i present
    have token := binaryToken_bounds (operatorAfter_sound present).terminal
    rcases binary_result_after value (right _) (lowercase (Cursor.byteAt text (skip text value.after))) with failed | consumed
    · rw [failed]; exact Nat.zero_le _
    · rw [consumed]; exact rightBound _ token.2.2

/-- The source-distance check makes this function total even for an arbitrary
out-of-domain operand reader. The equation below removes the check whenever
the reader returns cursors within the original source. -/
def checkedTail (text : Source) (level : Level) (right : Nat → Result) (value : Result) : Result :=
  let next := foldStep text level right value
  if next.after ≤ value.after then next
  else if _progress : text.length + 1 - next.after < text.length + 1 - value.after then
    checkedTail text level right next
  else invalid
termination_by text.length + 1 - value.after

theorem checkedTail_equation {text : Source} {level : Level} {right : Nat → Result}
    (rightBound : ∀ p, p ≤ text.length + 1 → (right p).after ≤ text.length + 1)
    {value : Result} (bounded : value.after ≤ text.length + 1) :
    checkedTail text level right value =
      let next := foldStep text level right value
      if next.after ≤ value.after then next else checkedTail text level right next := by
  rw [checkedTail]
  dsimp only
  split
  · rfl
  · have next := foldStep_bound (level := level) rightBound bounded
    split
    · rfl
    · omega

theorem checkedTail_zero_input (text : Source) (level : Level) (right : Nat → Result) {v : Result}
    (zero : v.after = 0) : checkedTail text level right v = invalid := by
  rw [checkedTail]
  simp only [foldStep, zero, ↓reduceIte, show invalid.after = 0 from rfl, Nat.le_refl]

theorem checkedTail_invalid (text : Source) (level : Level) (right : Nat → Result) :
    checkedTail text level right invalid = invalid := checkedTail_zero_input text level right rfl

variable {text : Source} {level : Level} {readOperand : Nat → Option Parsed}
variable (names : Environment) (boundsAt : Integer.Ranges)

private theorem summary_bounded (operandBounds : SourceBounds text (fun p v => readOperand p = some v)) :
    ∀ p, p ≤ text.length + 1 → (summarizeIn names boundsAt (readOperand p)).after ≤ text.length + 1 := by
  intro p bounded
  cases item : readOperand p with
  | none => exact Nat.zero_le _
  | some value =>
    obtain rejected | ⟨same, _⟩ := summary_cursor boundsAt names value
    · rw [rejected]; exact Nat.zero_le _
    · rw [same]; exact (operandBounds _ _ bounded item).2

private theorem rejected_tail (operandBounds : SourceBounds text (fun p v => readOperand p = some v))
    (left : Parsed) (positive : left.after ≠ 0) (bounded : left.after ≤ text.length + 1)
    (rejected : summarizeIn names boundsAt (some left) = invalid) :
    summarizeIn names boundsAt (readTail text level readOperand left) = invalid := by
  rw [readTail]
  split
  · exact rejected
  · rename_i present
    have token := binaryToken_bounds (operatorAfter_sound present).terminal
    cases rightEq : readOperand (operatorAfter text (skip text left.after) level) with
    | none => rfl
    | some right =>
      dsimp only
      have span := operandBounds _ _ token.2.2 rightEq
      cases joined : binary left right (lowercase (Cursor.byteAt text (skip text left.after))) with
      | none => rfl
      | some combined =>
        have same := binary_result joined
        have fold := binary_result_summary boundsAt names left right (lowercase (Cursor.byteAt text (skip text left.after))) positive (by omega)
        rw [rejected, joined] at fold
        have bad : summarizeIn names boundsAt (some combined) = invalid := by
          rw [← fold]; simp [binaryResult, invalid]
        have first := skip_bounds text left.after bounded
        have progress : text.length + 1 - combined.after < text.length + 1 - left.after := by omega
        simp only [progress, ↓reduceDIte]
        exact rejected_tail operandBounds combined (by omega) (by omega) bad
termination_by text.length + 1 - left.after
decreasing_by assumption

theorem checkedTail_summary (operandBounds : SourceBounds text (fun p v => readOperand p = some v))
    (left : Parsed) (positive : left.after ≠ 0) (bounded : left.after ≤ text.length + 1) :
    checkedTail text level (fun p => summarizeIn names boundsAt (readOperand p)) (summarizeIn names boundsAt (some left)) =
      summarizeIn names boundsAt (readTail text level readOperand left) := by
  obtain rejected | ⟨same, _⟩ := summary_cursor boundsAt names left
  · rw [rejected, checkedTail_invalid, rejected_tail names boundsAt operandBounds left positive bounded rejected]
  · rw [checkedTail_equation (summary_bounded names boundsAt operandBounds) (same ▸ bounded), readTail]
    dsimp only
    by_cases stop : operatorAfter text (skip text left.after) level = 0
    · simp [foldStep, levelTokenEnd_eq, same, positive, stop]
    · have token := binaryToken_bounds (operatorAfter_sound stop).terminal
      cases rightEq : readOperand (operatorAfter text (skip text left.after) level) with
      | none =>
        have step : foldStep text level (fun p => summarizeIn names boundsAt (readOperand p)) (summarizeIn names boundsAt (some left)) = invalid := by
          simp only [foldStep, levelTokenEnd_eq, same, positive, stop, ↓reduceIte, rightEq, show summarizeIn names boundsAt none = invalid from rfl, binary_invalid_right]
        simp only [step, same, stop, ↓reduceIte, show invalid.after = 0 from rfl, Nat.zero_le]
        rfl
      | some right =>
        have span := operandBounds _ _ token.2.2 rightEq
        have first := skip_bounds text left.after bounded
        have fusion := binary_result_summary boundsAt names left right (lowercase (Cursor.byteAt text (skip text left.after))) positive (by omega)
        have step : foldStep text level (fun p => summarizeIn names boundsAt (readOperand p)) (summarizeIn names boundsAt (some left)) =
            summarizeIn names boundsAt (binary left right (lowercase (Cursor.byteAt text (skip text left.after)))) := by
          simpa only [foldStep, levelTokenEnd_eq, same, positive, stop, ↓reduceIte, rightEq] using fusion
        rw [step, same]
        simp only [stop, ↓reduceIte]
        cases joined : binary left right (lowercase (Cursor.byteAt text (skip text left.after))) with
        | none => simp [summarizeIn, invalid]
        | some combined =>
          have finish := binary_result joined
          have progress : text.length + 1 - combined.after < text.length + 1 - left.after := by omega
          simp only [progress, ↓reduceDIte]
          obtain bad | ⟨cursor, _⟩ := summary_cursor boundsAt names combined
          · rw [bad, rejected_tail names boundsAt operandBounds combined (by omega) (by omega) bad]
            simp [invalid]
          · simp only [cursor, show ¬ combined.after ≤ left.after by omega, ↓reduceIte]
            exact checkedTail_summary operandBounds combined (by omega) (by omega)
termination_by text.length + 1 - left.after
decreasing_by assumption

end Silver.ScalarExpression.Native
