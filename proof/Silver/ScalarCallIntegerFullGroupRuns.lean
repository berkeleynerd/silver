module

public import Silver.ScalarCallIntegerFullGroups

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Compose Predicate ScalarExpression ScalarExpression.Native ScalarExpression.Precedence

theorem close_zero_input (text : Source) {v : FullResult} (zero : v.after = 0) :
    fullCloseResult text v = fullInvalid := by
  simp [fullCloseResult, closeResult, zero, symbol, skip, fullInvalid, invalid]

theorem close_zero (text : Source) {v : FullResult} (zero : (fullCloseResult text v).after = 0) :
    fullCloseResult text v = fullInvalid := by
  unfold fullCloseResult closeResult at zero ⊢
  dsimp only at zero ⊢
  split
  · rfl
  · rename_i positive
    simp only [positive, ↓reduceIte] at zero

theorem binary_zero {a b : FullResult} {code : Nat} (zero : (fullBinaryResult a b code).after = 0) :
    fullBinaryResult a b code = fullInvalid := by
  change (binaryResult a.toResult b.toResult code).after = 0 at zero
  suffices rejected : binaryResult a.toResult b.toResult code = invalid by
    simp [fullBinaryResult, rejected, fullInvalid, invalid]
  unfold binaryResult at zero ⊢
  dsimp only at zero ⊢
  generalize (if code = 43 then Integer.checkedAdd a.bounds b.bounds
    else if code = 45 then Integer.checkedSubtract a.bounds b.bounds
    else if code = 42 then Integer.checkedMultiply a.bounds b.bounds
    else if code = 47 then Integer.checkedDivide a.bounds b.bounds
    else if code = 109 then Integer.checkedModulo a.bounds b.bounds
    else if code = 114 then Integer.checkedRemainder a.bounds b.bounds
    else ⟨false, Integer.Interval.empty⟩) = result at zero ⊢
  split
  · rfl
  · rename_i allowed
    simp only [allowed, ↓reduceIte] at zero
    exact False.elim (allowed (Or.inr (Or.inl zero)))

theorem fold_zero {text : Source} {level : Level} {right : Nat → FullResult} {v : FullResult}
    (zero : (OutputReader.fold text level right v).after = 0) :
    OutputReader.fold text level right v = fullInvalid := by
  unfold OutputReader.fold at zero ⊢
  dsimp only at zero ⊢
  split
  · rfl
  · rename_i positive
    simp only [positive, ↓reduceIte] at zero
    split
    · rename_i stopped
      simp only [stopped, ↓reduceIte] at zero
      contradiction
    · rename_i operator
      simp only [operator, ↓reduceIte] at zero
      exact binary_zero zero

theorem tail_result_zero {text : Source} {level : Level} {right : Nat → FullResult} {v : FullResult}
    (zero : (OutputReader.tail text level right v).after = 0) :
    OutputReader.tail text level right v = fullInvalid := by
  rw [OutputReader.tail] at zero ⊢
  split
  · rename_i stopped
    simp only [stopped, ↓reduceIte] at zero
    exact fold_zero zero
  · rename_i advancing
    simp only [advancing, ↓reduceIte] at zero
    split
    · rename_i progress
      simp only [progress, ↓reduceDIte] at zero
      exact tail_result_zero zero
    · rfl
termination_by text.length + 1 - v.after
decreasing_by assumption

def resumeFull (text : Source) (factor term : Nat → FullResult) (closed : FullResult) : FullResult :=
  OutputReader.tail text .adding term (OutputReader.tail text .multiplying factor closed)

theorem group_step_equation (text : Source) (factor term : Nat → FullResult) (value : FullResult) (outer : Bool) :
    OutputReader.groupStep text factor term value outer =
      if outer then resumeFull text factor term (fullCloseResult text value) else fullCloseResult text value := by
  unfold OutputReader.groupStep
  dsimp only
  split
  · rename_i failed
    have rejected : fullCloseResult text value = fullInvalid :=
      failed.elim (close_zero_input text) (close_zero text)
    cases outer <;> simp [rejected, resumeFull, tail_invalid]
  · cases outer with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, resumeFull]
      split
      · rename_i failed
        rw [tail_result_zero failed, tail_invalid]
      · rfl

theorem group_tail_closeRun (text : Source) (factor term : Nat → FullResult) (count : Nat) (value : FullResult) :
    OutputReader.groupTail text factor term count value =
      closeRun (fullCloseResult text) (resumeFull text factor term) count value := by
  have empty (k : Nat) : closeRun (fullCloseResult text) (resumeFull text factor term) k fullInvalid = fullInvalid := by
    induction k with
    | zero => exact close_zero_input text rfl
    | succ k ih => simpa only [closeRun, close_zero_input text (v := fullInvalid) rfl, resumeFull, tail_invalid] using ih
  induction count generalizing value with
  | zero => simp only [OutputReader.groupTail, closeRun, group_step_equation, Bool.false_eq_true, ↓reduceIte]
  | succ n ih =>
    simp only [OutputReader.groupTail, group_step_equation, ↓reduceIte, closeRun]
    split
    · rename_i failed
      have invalidNext := tail_result_zero (show
        (OutputReader.tail text .adding term (OutputReader.tail text .multiplying factor (fullCloseResult text value))).after = 0 from failed)
      change resumeFull text factor term (fullCloseResult text value) = fullInvalid at invalidNext
      rw [invalidNext, empty]
    · exact ih _

/-- Compressing consecutive opening tokens preserves the complete native
result, including the read mask and every failing intermediate result. -/
theorem grouped_run (text : Source) (factor term read : Nat → FullResult)
    (atOpening : ∀ {p q}, p ≤ text.length + 1 → SymbolAt text p 40 q →
      read p = resumeFull text factor term (fullCloseResult text (read q)))
    (p : Nat) (bounded : p ≤ text.length + 1) :
    let run := openings text p 0 bounded
    OutputReader.groupTail text factor term run.additional (read run.position) = fullCloseResult text (read p) := by
  dsimp only
  rw [group_tail_closeRun]
  exact openings_closeRun read _ _ atOpening p 0 bounded

/-- At a physical opening, the same primary result is followed by the
multiplying and adding tails, with no leading-sign or absolute-value arm. -/
theorem expression_opening (text : Source) (primary : Nat → FullResult) (child : FullResult)
    {p q : Nat} (opening : SymbolAt text p 40 q)
    (selected : primary (skip text p) = fullCloseResult text child) (sign : Bool) :
    OutputReader.expression text primary p sign =
      resumeFull text (OutputReader.factor text primary) (OutputReader.term text primary) (fullCloseResult text child) := by
  have fixed : skip text (skip text p) = skip text p := QualifiedNames.skip_idempotent text p
  have noWord : wordAfter text (skip text p) ("abs".toList.map Char.toNat) = 0 := by
    simp [wordAfter, ScalarExpression.nameAfter, Named.identifierEnd, opening.1, opening.2.2.1, Named.letter]
  have signed : OutputReader.signedTerm text primary p sign = OutputReader.term text primary (skip text p) := by
    simp only [OutputReader.signedTerm, opening.1, Nat.not_lt.mpr opening.2.1, or_self, ↓reduceIte,
      AtLevel, opening.2.2.1, Nat.reduceEqDiff, not_false_eq_true]
  have factor : OutputReader.factor text primary (skip text p) = fullCloseResult text child := by
    simpa only [OutputReader.factor, fixed, noWord, ↓reduceIte] using selected
  simp only [OutputReader.expression, signed, OutputReader.term, factor]
  by_cases closed : (fullCloseResult text child).after = 0
  · simp only [closed, ↓reduceIte, show fullInvalid.after = 0 from rfl]
    simp only [resumeFull, close_zero text closed, tail_invalid]
  · simp only [closed, ↓reduceIte]
    change (if (OutputReader.tail text .multiplying (OutputReader.factor text primary) (fullCloseResult text child)).after = 0
      then fullInvalid else OutputReader.tail text .adding (OutputReader.term text primary)
        (OutputReader.tail text .multiplying (OutputReader.factor text primary) (fullCloseResult text child))) = _
    split
    · rename_i failed
      simp only [resumeFull, tail_result_zero failed, tail_invalid]
    · rfl

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
