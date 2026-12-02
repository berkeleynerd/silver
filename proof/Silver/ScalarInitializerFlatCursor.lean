module

public import Silver.ScalarOutputIntegerGroups

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader
open Precedence

/-- Both the full result and its four-field projection use the same cursor. -/
def Same (effects : Bool) (actual expected : FullResult) : Prop :=
  if effects then actual = expected else actual.toResult = expected.toResult

def CursorFrom (text : Source) (low n : Nat) : Prop := n = 0 ∨ (low ≤ n ∧ n ≤ text.length + 1)

structure Matches (effects : Bool) (text : Source) (low : Nat) (actual expected : FullResult) : Prop where
  same : Same effects actual expected
  cursor : CursorFrom text low expected.after

def From (effects : Bool) (text : Source) (low : Nat) (actual expected : Nat → FullResult) : Prop :=
  ∀ q, low ≤ q → q ≤ text.length + 1 → Matches effects text low (actual q) (expected q)

namespace Matches

variable {e : Bool} {t : Source} {k : Nat} {a b c d : FullResult}

theorem afterEq (h : Matches e t k a b) : a.after = b.after := by
  have s := h.same
  cases e with
  | false => exact congrArg Result.after s
  | true => exact congrArg (fun v : FullResult => v.after) s

theorem identical (x : FullResult) (within : CursorFrom t k x.after) : Matches e t k x x :=
  ⟨by cases e <;> rfl, within⟩

theorem invalidResult : Matches e t k fullInvalid fullInvalid := identical _ (Or.inl rfl)

theorem unary (h : Matches e t k a b) (op : Nat) : Matches e t k (fullUnaryResult a op) (fullUnaryResult b op) := by
  refine ⟨?_, ?_⟩
  · have s := h.same
    cases e with
    | false => exact congrArg (fun z => unaryOperatorResult z op) s
    | true => exact congrArg (fun z => fullUnaryResult z op) s
  · simp only [fullUnaryResult, unaryOperatorResult]
    repeat' first | exact Or.inl rfl | exact h.cursor | split

theorem binary (h : Matches e t k a b) (j : Matches e t k c d) (op : Nat) :
    Matches e t k (fullBinaryResult a c op) (fullBinaryResult b d op) := by
  refine ⟨?_, ?_⟩
  · have x := h.same
    have y := j.same
    cases e with
    | false => change binaryResult a.toResult c.toResult op = binaryResult b.toResult d.toResult op
               rw [show a.toResult = b.toResult from x, show c.toResult = d.toResult from y]
    | true => change fullBinaryResult a c op = fullBinaryResult b d op
              rw [show a = b from x, show c = d from y]
  · change CursorFrom _ _ (binaryResult b.toResult d.toResult op).after
    rcases binary_result_after b.toResult d.toResult op with z | kept
    · exact Or.inl z
    · rw [kept]; exact j.cursor

theorem close (h : Matches e t k a b) : Matches e t k (fullCloseResult t a) (fullCloseResult t b) := by
  refine ⟨?_, ?_⟩
  · have x := h.same
    cases e with
    | false => exact congrArg (closeResult t) x
    | true => exact congrArg (fullCloseResult t) x
  · change CursorFrom t k (closeResult t b.toResult).after
    simp only [closeResult]
    split
    · exact Or.inl rfl
    · rename_i opened
      rcases h.cursor with z | ⟨lower, upper⟩
      · simp [z, symbol, skip] at opened
      · have reaches := symbol_bounds upper opened
        exact Or.inr ⟨Nat.le_trans lower (Nat.le_of_lt reaches.1), reaches.2⟩

theorem number {p : Nat} (low : k ≤ p) (within : p ≤ t.length + 1) (sign : Bool) :
    Matches e t k (fullLiteralResult (ScalarLiteral.read t p) sign) (fullLiteralResult (ScalarLiteral.read t p) sign) := by
  apply identical
  simp only [fullLiteralResult, literalResult]
  split
  · exact Or.inl rfl
  · rename_i good
    have nonzero : (ScalarLiteral.read t p).after ≠ 0 := fun z => good (Or.inl z)
    have h := ScalarLiteral.integer_bounds (ScalarLiteral.read_sound within nonzero)
    exact Or.inr ⟨Nat.le_trans low (Nat.le_of_lt h.1), h.2.1⟩

theorem foldAt {left right : Nat → FullResult} (read : From e t k left right) (h : Matches e t k a b)
    (level : Level) : Matches e t k (fold t level left a) (fold t level right b) := by
  simp only [fold, h.afterEq, levelTokenEnd_eq]
  split
  · exact invalidResult
  · rename_i present
    split
    · exact h
    · rename_i op
      obtain ⟨low, within⟩ := h.cursor.resolve_left present
      have skipped := skip_bounds t b.after within
      have tok := binaryToken_bounds (operatorAfter_sound op).terminal
      exact h.binary (read _ (by omega) tok.2.2) _

theorem tailAt {left right : Nat → FullResult} (read : From e t k left right) {a b : FullResult} (h : Matches e t k a b)
    (level : Level) : Matches e t k (tail t level left a) (tail t level right b) := by
  conv => lhs; rw [tail]
  conv => rhs; rw [tail]
  have same := foldAt read h level
  simp only [same.afterEq, h.afterEq]
  split
  · exact same
  · split
    · exact tailAt read same level
    · exact invalidResult
termination_by t.length + 1 - b.after
decreasing_by assumption

theorem factorAt {left right : Nat → FullResult} (read : From e t k left right) :
    From e t k (factor t left) (factor t right) := by
  intro p low within
  simp only [factor]
  split
  · exact read _ low within
  · rename_i present
    have span := (wordAfter_sound present).bounds
    have skipped := skip_bounds t p within
    exact (read _ (by omega) span.2).unary _

theorem termAt {left right : Nat → FullResult} (read : From e t k left right) :
    From e t k (term t left) (term t right) := by
  intro p low within
  have head := factorAt read p low within
  simp only [term, head.afterEq]
  split
  · exact invalidResult
  · exact tailAt (factorAt read) head _

theorem signedAt {left right : Nat → FullResult} (read : From e t k left right) (p : Nat)
    (low : k ≤ p) (within : p ≤ t.length + 1) (sign : Bool) :
    Matches e t k (signedTerm t left p sign) (signedTerm t right p sign) := by
  simp only [signedTerm]
  split
  · exact invalidResult
  · rename_i goodFirst
    have skipped := skip_bounds t p within
    split
    · exact termAt read _ (by omega) skipped.2
    · split
      · exact invalidResult
      · have start := skip_bounds t (skip t p + 1) (by omega)
        split
        · exact number (by omega) start.2 _
        · exact (termAt read _ (by omega) start.2).unary _

theorem expressionAt {left right : Nat → FullResult} (read : From e t k left right) (p : Nat)
    (low : k ≤ p) (within : p ≤ t.length + 1) (sign : Bool) :
    Matches e t k (expression t left p sign) (expression t right p sign) := by
  have head := signedAt read p low within sign
  simp only [expression, head.afterEq]
  split
  · exact invalidResult
  · exact tailAt (termAt read) head _

theorem groupStepAt {left right : Nat → FullResult} (read : From e t k left right) (h : Matches e t k a b)
    (outer : Bool) : Matches e t k
      (groupStep t (factor t left) (term t left) a outer) (groupStep t (factor t right) (term t right) b outer) := by
  have closed := h.close
  have product := tailAt (factorAt read) closed .multiplying
  simp only [groupStep, h.afterEq, closed.afterEq, product.afterEq]
  split
  · exact invalidResult
  · split
    · exact closed
    · split
      · exact invalidResult
      · exact tailAt (termAt read) product _

theorem groupTailAt {left right : Nat → FullResult} (read : From e t k left right) (h : Matches e t k a b)
    (count : Nat) : Matches e t k (groupTail t (factor t left) (term t left) count a)
      (groupTail t (factor t right) (term t right) count b) := by
  induction count generalizing a b with
  | zero => exact groupStepAt read h false
  | succ n ih =>
    have step := groupStepAt read h true
    simp only [groupTail, step.afterEq]
    split
    · exact step
    · exact ih step

theorem groupAt {left right : Nat → FullResult} (read : From e t k left right) (p : Nat)
    (low : k ≤ p) (within : p ≤ t.length + 1) :
    Matches e t k (group t (factor t left) (term t left) (fun q => expression t left q true) p within)
      (group t (factor t right) (term t right) (fun q => expression t right q true) p within) := by
  have whereAt := openings_bounds t p 0 within
  have inner := expressionAt read _ (Nat.le_trans low whereAt.1) whereAt.2.1 true
  simp only [group, inner.afterEq]
  split
  · exact invalidResult
  · exact groupTailAt read inner _

end Matches
end Silver.ScalarExpression.Native.OutputReader.FlatReader
