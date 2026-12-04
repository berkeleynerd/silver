module

public import Silver.ScalarExpressionFullResult
public import Silver.ScalarPrecedenceCheckedExpression

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader
open Precedence

/-- The relocated fold carries the whole native result. A delimiter returns
the accumulator, including its exact read mask, even if that mask is empty. -/
def fold (text : Source) (level : Level) (right : Nat → FullResult) (value : FullResult) : FullResult :=
  let operator := skip text value.after
  let after := levelTokenEnd text operator level
  if value.after = 0 then fullInvalid
  else if after = 0 then value
  else fullBinaryResult value (right after) (lowercase (Cursor.byteAt text operator))

theorem fold_projection (text level right value) :
    (fold text level right value).toResult =
      foldStep text level (fun p => (right p).toResult) value.toResult := by
  unfold fold foldStep
  dsimp only
  split <;> first | rfl | split <;> rfl

def tail (text : Source) (level : Level) (right : Nat → FullResult) (value : FullResult) : FullResult :=
  let next := fold text level right value
  if next.after ≤ value.after then next
  else if _h : text.length + 1 - next.after < text.length + 1 - value.after then
    tail text level right next
  else fullInvalid
termination_by text.length + 1 - value.after

theorem tail_projection (text level right value) :
    (tail text level right value).toResult =
      checkedTail text level (fun p => (right p).toResult) value.toResult := by
  rw [tail, checkedTail, ← fold_projection]
  split
  · rfl
  · split
    · exact tail_projection text level right _
    · rfl
termination_by text.length + 1 - value.after

/-- Erase the auxiliary recursion guard on every input in the native cursor
domain. The equation retains all five fields, on success and on rejection. -/
theorem tail_equation {text : Source} {level : Level} {right : Nat → FullResult} {value : FullResult}
    (rightBound : ∀ p, p ≤ text.length + 1 → (right p : FullResult).after ≤ text.length + 1)
    (bound : value.after ≤ text.length + 1) :
    tail text level right value =
      let next := fold text level right value
      if next.after ≤ value.after then next else tail text level right next := by
  rw [tail]
  dsimp only
  split
  · rfl
  · rename_i later
    have next := foldStep_bound (text := text) (level := level) (right := fun p => (right p).toResult)
      rightBound (value := value.toResult) bound
    rw [← fold_projection] at next
    split
    · rfl
    · omega

def factor (text : Source) (primary : Nat → FullResult) (p : Nat) : FullResult :=
  let after := wordAfter text (skip text p) ("abs".toList.map Char.toNat)
  if after = 0 then primary p else fullUnaryResult (primary after) 97

def term (text : Source) (primary : Nat → FullResult) (p : Nat) : FullResult :=
  let head := factor text primary p
  if head.after = 0 then fullInvalid else tail text .multiplying (factor text primary) head

def signedTerm (text : Source) (primary : Nat → FullResult) (p : Nat) (allowSign : Bool) : FullResult :=
  let first := skip text p
  if first = 0 ∨ first > text.length then fullInvalid
  else if ¬ AtLevel text first .adding then term text primary first
  else if !allowSign then fullInvalid
  else
    let start := skip text (first + 1)
    let number := ScalarLiteral.read text start
    if Cursor.byteAt text first = 45 ∧ number.after ≠ 0 ∧ number.value = ScalarLiteral.maxMagnitude ∧
        levelTokenEnd text (skip text number.after) .multiplying = 0 then fullLiteralResult number true
    else fullUnaryResult (term text primary start) (Cursor.byteAt text first)

def expression (text : Source) (primary : Nat → FullResult) (p : Nat) (allowSign : Bool) : FullResult :=
  let head := signedTerm text primary p allowSign
  if head.after = 0 then fullInvalid else tail text .adding (term text primary) head

theorem factor_projection (text primary p) :
    (factor text primary p).toResult = checkedFactor text (fun q => (primary q).toResult) p := by
  unfold factor checkedFactor
  dsimp only
  split <;> rfl

theorem term_projection (text primary p) :
    (term text primary p).toResult = checkedTerm text (fun q => (primary q).toResult) p := by
  unfold term checkedTerm
  have same : checkedFactor text (fun q => (primary q).toResult) =
      fun q => (factor text primary q).toResult := funext (fun q => (factor_projection text primary q).symm)
  rw [same]
  dsimp only
  split <;> first | rfl | exact tail_projection ..

theorem signedTerm_projection (text primary p allowSign) :
    (signedTerm text primary p allowSign).toResult =
      checkedSignedTerm text (fun q => (primary q).toResult) p allowSign := by
  unfold signedTerm checkedSignedTerm
  simp only [levelTokenEnd_eq, ← term_projection]
  repeat' first | split | rfl

theorem expression_projection (text primary p allowSign) :
    (expression text primary p allowSign).toResult =
      checkedExpression text (fun q => (primary q).toResult) p allowSign := by
  unfold expression checkedExpression
  have same : checkedTerm text (fun q => (primary q).toResult) =
      fun q => (term text primary q).toResult := funext (fun q => (term_projection text primary q).symm)
  simp only [← signedTerm_projection, same]
  split <;> first | rfl | exact tail_projection ..

end Silver.ScalarExpression.Native.OutputReader
