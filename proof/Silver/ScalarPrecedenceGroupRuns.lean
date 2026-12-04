module

public import Silver.ScalarPrecedenceCheckedExpression

@[expose] public section

/-! Consecutive opening delimiters may share one native stack frame. Closing
an inner primary must first run both tails of the surrounding expression. -/
namespace Silver.ScalarExpression.Precedence

def closeGroup (text : Source) (parsed : Option Parsed) : Option Parsed := do
  let value ← parsed
  let closed := symbol text value.after 41
  if closed = 0 then none else some ⟨closed, .parenthesized value.expression⟩

def resumeGroup (text : Source) (primary : Nat → Option Parsed) (closed : Option Parsed) : Option Parsed :=
  (closed.bind (readTail text .multiplying (readFactor text primary))).bind
    (readTail text .adding (readTerm text primary))

/-- The ordinary recursive grammar itself gives this equation at an opening
delimiter, even when the child, closing token, or a following operand fails. -/
theorem readExpression_opening (text : Source) (atom child : Nat → Option Parsed)
    {p q : Nat} (opening : SymbolAt text p 40 q) (allowSign : Bool) :
    readExpression text (readPrimary text atom child) p allowSign =
      resumeGroup text (readPrimary text atom child) (closeGroup text (child q)) := by
  have fixed : skip text (skip text p) = skip text p := QualifiedNames.skip_idempotent text p
  have present : symbol text (skip text p) 40 = q := by
    simpa only [symbol, fixed] using (symbolAt_iff.mp opening).1
  have next : q ≠ 0 := (symbolAt_iff.mp opening).2
  have noWord : wordAfter text (skip text p) ("abs".toList.map Char.toNat) = 0 := by
    simp [wordAfter, nameAfter, Named.identifierEnd, opening.1, opening.2.2.1, Named.letter]
  change (readSignedTerm text (readPrimary text atom child) p allowSign).bind _ = _
  have head : readSignedTerm text (readPrimary text atom child) p allowSign =
      (closeGroup text (child q)).bind (readTail text .multiplying (readFactor text (readPrimary text atom child))) := by
    simp only [readSignedTerm, opening.1, Nat.not_lt.mpr opening.2.1, or_self, ↓reduceIte,
      AtLevel, opening.2.2.1, Nat.reduceEqDiff, not_false_eq_true, readTerm]
    congr 1
    simp only [readFactor, fixed, noWord, ↓reduceIte, readPrimary, present, next, closeGroup]
  rw [head]
  rfl

structure OpeningRun where
  position : Nat
  additional : Nat
  deriving DecidableEq, Repr

/-- Position begins just after the first opening. The accumulator counts
additional opening tokens, with trivia consumed by the ordinary symbol reader. -/
def openings (text : Source) (p count : Nat) (bounded : p ≤ text.length + 1) : OpeningRun :=
  let after := symbol text p 40
  if found : after ≠ 0 then
    openings text after (count + 1) (symbol_bounds bounded found).2
  else ⟨p, count⟩
termination_by text.length + 1 - p
decreasing_by
  have := symbol_bounds bounded (show symbol text p 40 ≠ 0 by assumption)
  omega

theorem openings_bounds (text : Source) (p count : Nat) (bounded : p ≤ text.length + 1) :
    let run := openings text p count bounded
    p ≤ run.position ∧ run.position ≤ text.length + 1 ∧
      count ≤ run.additional ∧ run.additional - count ≤ run.position - p := by
  rw [openings]
  dsimp only
  split
  · rename_i found
    have span := symbol_bounds bounded found
    have rest := openings_bounds text _ (count + 1) span.2
    dsimp only at rest
    omega
  · dsimp only; omega
termination_by text.length + 1 - p
decreasing_by
  have := symbol_bounds bounded (show symbol text p 40 ≠ 0 by assumption)
  omega

def closeRun {α : Type} (close resume : α → α) : Nat → α → α
  | 0, value => close value
  | n + 1, value => closeRun close resume n (resume (close value))

/-- Induction on successive original source positions. Each compressed opener
accounts for exactly one close and the two tails of that enclosing group. -/
theorem openings_closeRun {α : Type} {text : Source} (read : Nat → α) (close resume : α → α)
    (atOpening : ∀ {p q}, p ≤ text.length + 1 → SymbolAt text p 40 q → read p = resume (close (read q)))
    (p count : Nat) (bounded : p ≤ text.length + 1) :
    let run := openings text p count bounded
    closeRun close resume run.additional (read run.position) = closeRun close resume count (read p) := by
  rw [openings]
  dsimp only
  split
  · rename_i found
    have span := symbol_bounds bounded found
    rw [openings_closeRun read close resume atOpening _ (count + 1) span.2, closeRun,
      ← atOpening bounded (symbolAt_iff.mpr ⟨rfl, found⟩)]
  · rfl
termination_by text.length + 1 - p
decreasing_by
  have := symbol_bounds bounded (show symbol text p 40 ≠ 0 by assumption)
  omega

end Silver.ScalarExpression.Precedence

namespace Silver.ScalarExpression.Native
open Precedence

private theorem close_zero_input (text : Source) {v : Result} (zero : v.after = 0) : closeResult text v = invalid := by
  simp [closeResult, zero, symbol, skip]

private theorem foldStep_zero {text : Source} {level : Level} {right : Nat → Result} {v : Result}
    (zero : (foldStep text level right v).after = 0) : foldStep text level right v = invalid := by
  unfold foldStep at zero ⊢
  dsimp only at zero ⊢
  split
  · rfl
  · rename_i first
    simp only [first, ↓reduceIte] at zero
    split
    · rename_i stopped
      simp only [stopped, ↓reduceIte] at zero
      contradiction
    · rename_i active
      simp only [active, ↓reduceIte] at zero
      unfold binaryResult at zero ⊢
      dsimp only at zero ⊢
      generalize c : (if lowercase (Cursor.byteAt text (skip text v.after)) = 43 then _ else _) = check at zero ⊢
      split
      · rfl
      · rename_i valid
        simp only [valid, ↓reduceIte] at zero
        have good := not_or.mp valid
        exact False.elim ((not_or.mp good.2).1 zero)

theorem checkedTail_zero {text : Source} {level : Level} {right : Nat → Result} {v : Result}
    (zero : (checkedTail text level right v).after = 0) : checkedTail text level right v = invalid := by
  rw [checkedTail] at zero ⊢
  split
  · rename_i stopped
    simp only [stopped, ↓reduceIte] at zero
    exact foldStep_zero zero
  · rename_i advanced
    simp only [advanced, ↓reduceIte] at zero
    split
    · rename_i progress
      simp only [progress, ↓reduceDIte] at zero
      exact checkedTail_zero zero
    · rfl
termination_by text.length + 1 - v.after
decreasing_by assumption

def resumeClosed (text : Source) (factor term : Nat → Result) (closed : Result) : Result :=
  checkedTail text .adding term (checkedTail text .multiplying factor closed)

def checkedGroupStep (text : Source) (factor term : Nat → Result) (value : Result) (hasOuter : Bool) : Result :=
  let closed := closeResult text value
  if value.after = 0 ∨ closed.after = 0 then invalid
  else if !hasOuter then closed
  else
    let product := checkedTail text .multiplying factor closed
    if product.after = 0 then invalid else checkedTail text .adding term product

theorem checkedGroupStep_equation (text : Source) (factor term : Nat → Result) (value : Result) (outer : Bool) :
    checkedGroupStep text factor term value outer =
      if outer then resumeClosed text factor term (closeResult text value) else closeResult text value := by
  have closeZero (h : (closeResult text value).after = 0) : closeResult text value = invalid := by
    unfold closeResult at h ⊢
    dsimp only at h ⊢
    split
    · rfl
    · rename_i positive
      simp only [positive, ↓reduceIte] at h
  unfold checkedGroupStep
  dsimp only
  split
  · rename_i failed
    have rejected : closeResult text value = invalid := failed.elim (close_zero_input text) closeZero
    cases outer <;> simp [rejected, resumeClosed, checkedTail_invalid]
  · cases outer with
    | false => rfl
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, resumeClosed]
      split
      · rename_i failed
        exact (checkedTail_zero_input _ _ _ failed).symm
      · rfl

def checkedGroupTail (text : Source) (factor term : Nat → Result) : Nat → Result → Result
  | 0, value => checkedGroupStep text factor term value false
  | count + 1, value =>
    let next := checkedGroupStep text factor term value true
    if next.after = 0 then next else checkedGroupTail text factor term count next

theorem checkedGroupTail_closeRun (text : Source) (factor term : Nat → Result) (count : Nat) (value : Result) :
    checkedGroupTail text factor term count value =
      closeRun (closeResult text) (resumeClosed text factor term) count value := by
  have empty (k : Nat) : closeRun (closeResult text) (resumeClosed text factor term) k invalid = invalid := by
    induction k with
    | zero => rfl
    | succ k ih => simpa only [closeRun, close_invalid, resumeClosed, checkedTail_invalid] using ih
  induction count generalizing value with
  | zero => simp only [checkedGroupTail, closeRun, checkedGroupStep_equation, Bool.false_eq_true, ↓reduceIte]
  | succ n ih =>
    simp only [checkedGroupTail, checkedGroupStep_equation, ↓reduceIte, closeRun]
    split
    · rename_i failed
      have invalidNext := checkedTail_zero (show
        (checkedTail text .adding term (checkedTail text .multiplying factor (closeResult text value))).after = 0 from failed)
      change resumeClosed text factor term (closeResult text value) = invalid at invalidNext
      rw [invalidNext, empty]
    · exact ih _

/-- Starting just after the first opening, the optimized opener count and raw
group-tail recurrence return the same cursor, checked bounds, operand count,
staticness and failure as the ordinary recursive expression. -/
theorem grouped_run (text : Source) (factor term read : Nat → Result)
    (atOpening : ∀ {p q}, p ≤ text.length + 1 → SymbolAt text p 40 q →
      read p = resumeClosed text factor term (closeResult text (read q)))
    (p : Nat) (bounded : p ≤ text.length + 1) :
    let run := openings text p 0 bounded
    checkedGroupTail text factor term run.additional (read run.position) = closeResult text (read p) := by
  dsimp only
  rw [checkedGroupTail_closeRun]
  exact openings_closeRun read _ _ atOpening p 0 bounded

private theorem summarized_tail {text level} (names : Environment) (boundsAt : Integer.Ranges)
    (rhs : Nat → Option Parsed) (span : SourceBounds text (fun p v => rhs p = some v))
    (head : Option Parsed) (headBounds : ∀ v, head = some v → v.after ≠ 0 ∧ v.after ≤ text.length + 1) :
    checkedTail text level (fun q => summarizeIn names boundsAt (rhs q)) (summarizeIn names boundsAt head) =
      summarizeIn names boundsAt (head.bind (readTail text level rhs)) := by
  have h := checkedTail_bind_summary (level := level) names boundsAt rhs span head headBounds
  dsimp only at h
  by_cases zero : (summarizeIn names boundsAt head).after = 0
  · rw [checkedTail_zero_input _ _ _ zero]
    simpa only [zero, ↓reduceIte] using h
  · simpa only [zero, ↓reduceIte] using h

private theorem tail_success_bounds {text level readOperand} (operand : SourceBounds text (fun p v => readOperand p = some v))
    {head : Option Parsed} (headBounds : ∀ v, head = some v → v.after ≠ 0 ∧ v.after ≤ text.length + 1) :
    ∀ v, head.bind (readTail text level readOperand) = some v → v.after ≠ 0 ∧ v.after ≤ text.length + 1 := by
  intro v reading
  obtain ⟨first, initial, found⟩ := Option.bind_eq_some_iff.mp reading
  have start := headBounds first initial
  have source := readTail_sound (Operand := fun p v => readOperand p = some v) (fun _ _ _ h => h) found
  have bounds := source.bounds operand start.2
  exact ⟨by omega, bounds.2⟩

theorem resumeClosed_summary (names : Environment) (boundsAt : Integer.Ranges)
    {text : Source} {primary : Nat → Option Parsed} (span : SourceBounds text (fun p v => primary p = some v))
    (head : Option Parsed) (headBounds : ∀ v, head = some v → v.after ≠ 0 ∧ v.after ≤ text.length + 1) :
    resumeClosed text (checkedFactor text (fun q => summarizeIn names boundsAt (primary q)))
        (checkedTerm text (fun q => summarizeIn names boundsAt (primary q))) (summarizeIn names boundsAt head) =
      summarizeIn names boundsAt (resumeGroup text primary head) := by
  have factors : checkedFactor text (fun q => summarizeIn names boundsAt (primary q)) =
      fun q => summarizeIn names boundsAt (readFactor text primary q) := funext (checked_factor_summary names boundsAt)
  unfold resumeClosed resumeGroup
  rw [factors, summarized_tail names boundsAt _ (factor_reader_bounds span) head headBounds]
  rw [checkedTail_right_congr (fun q b => checked_term_summary names boundsAt span q b)]
  exact summarized_tail names boundsAt _ (term_reader_bounds span) _ (tail_success_bounds (factor_reader_bounds span) headBounds)

/-- Supply the original atom and recursively read child to connect the actual
resume-after-close step to the grammar at each source opening. The proof keeps
the preceding and following checked intermediates and the failure projection. -/
theorem opening_result (names : Environment) (boundsAt : Integer.Ranges) {text : Source}
    (atom child : Nat → Option Parsed)
    (primaryBounds : SourceBounds text (fun p v => readPrimary text atom child p = some v))
    (childBounds : SourceBounds text (fun p v => child p = some v))
    {p q : Nat} (opening : SymbolAt text p 40 q) (sign : Bool) :
    summarizeIn names boundsAt (readExpression text (readPrimary text atom child) p sign) =
      let primary := fun i => summarizeIn names boundsAt (readPrimary text atom child i)
      resumeClosed text (checkedFactor text primary) (checkedTerm text primary)
        (closeResult text (summarizeIn names boundsAt (child q))) := by
  dsimp only
  rw [readExpression_opening text atom child opening]
  have same := close_group_summary boundsAt text names (child q)
  change closeResult text (summarizeIn names boundsAt (child q)) = summarizeIn names boundsAt (closeGroup text (child q)) at same
  rw [same]
  apply Eq.symm
  apply resumeClosed_summary names boundsAt primaryBounds
  intro v found
  unfold closeGroup at found
  obtain ⟨inner, readInner, closed⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at closed
  split at closed
  · cases closed
  · rename_i present
    cases closed
    have qBound : q ≤ text.length + 1 := by have h := opening.2.1; rw [opening.2.2.2]; omega
    exact ⟨present, (symbol_bounds (childBounds _ _ qBound readInner).2 present).2⟩

theorem grouped_ordinary_read (names : Environment) (boundsAt : Integer.Ranges) {text : Source}
    (atom child : Nat → Option Parsed) (ordinary : ∀ p, p ≤ text.length + 1 →
      child p = readExpression text (readPrimary text atom child) p true)
    (primaryBounds : SourceBounds text (fun p v => readPrimary text atom child p = some v))
    (childBounds : SourceBounds text (fun p v => child p = some v))
    (p : Nat) (bounded : p ≤ text.length + 1) :
    let run := openings text p 0 bounded
    let primary := fun i => summarizeIn names boundsAt (readPrimary text atom child i)
    checkedGroupTail text (checkedFactor text primary) (checkedTerm text primary)
      run.additional (summarizeIn names boundsAt (child run.position)) =
        closeResult text (summarizeIn names boundsAt (child p)) := by
  dsimp only
  apply grouped_run text _ _ (fun i => summarizeIn names boundsAt (child i)) _ p bounded
  intro position opened bound source
  rw [ordinary position bound]
  exact opening_result names boundsAt atom child primaryBounds childBounds source true

end Silver.ScalarExpression.Native
