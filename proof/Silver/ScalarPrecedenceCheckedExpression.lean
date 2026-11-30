module

public import Silver.ScalarPrecedenceCheckedTail

@[expose] public section

/-! Result-level precedence phases parameterized by the selected primary
reader. Grouping and array lookup provide this primary in their own domains. -/
namespace Silver.ScalarExpression.Native
open Precedence

def checkedFactor (text : Source) (primary : Nat → Result) (p : Nat) : Result :=
  let after := wordAfter text (skip text p) ("abs".toList.map Char.toNat)
  if after = 0 then primary p else unaryOperatorResult (primary after) 97

def checkedTerm (text : Source) (primary : Nat → Result) (p : Nat) : Result :=
  let head := checkedFactor text primary p
  if head.after = 0 then invalid else checkedTail text .multiplying (checkedFactor text primary) head

def checkedSignedTerm (text : Source) (primary : Nat → Result) (p : Nat) (allowSign : Bool) : Result :=
  let first := skip text p
  if first = 0 ∨ first > text.length then invalid
  else if ¬ AtLevel text first .adding then checkedTerm text primary first
  else if !allowSign then invalid
  else
    let start := skip text (first + 1)
    let number := ScalarLiteral.read text start
    if Cursor.byteAt text first = 45 ∧ number.after ≠ 0 ∧ number.value = ScalarLiteral.maxMagnitude ∧
        operatorAfter text (skip text number.after) .multiplying = 0 then
      literalResult number true
    else unaryOperatorResult (checkedTerm text primary start) (Cursor.byteAt text first)

def checkedExpression (text : Source) (primary : Nat → Result) (p : Nat) (allowSign : Bool) : Result :=
  let head := checkedSignedTerm text primary p allowSign
  if head.after = 0 then invalid else checkedTail text .adding (checkedTerm text primary) head

variable (names : Environment) (boundsAt : Integer.Ranges) {text : Source} {primary : Nat → Option Parsed}

theorem checked_factor_summary (p : Nat) :
    checkedFactor text (fun q => summarizeIn names boundsAt (primary q)) p =
      summarizeIn names boundsAt (readFactor text primary p) := by
  unfold checkedFactor readFactor
  dsimp only
  split
  · rfl
  · exact absolute_result_summary boundsAt names _

theorem factor_reader_bounds (span : SourceBounds text (fun p v => primary p = some v)) :
    SourceBounds text (fun p v => readFactor text primary p = some v) := by
  intro p v b found
  exact FactorAt.bounds span p v b (readFactor_sound (fun _ _ _ h => h) _ _ b found)

theorem term_reader_bounds (span : SourceBounds text (fun p v => primary p = some v)) :
    SourceBounds text (fun p v => readTerm text primary p = some v) := by
  intro p v b found
  exact TermAt.bounds span p v b (readTerm_sound (fun _ _ _ h => h) _ _ b found)

theorem checkedTail_bind_summary {level : Level} (rhs : Nat → Option Parsed)
    (span : SourceBounds text (fun p v => rhs p = some v)) (head : Option Parsed)
    (headBounds : ∀ v, head = some v → v.after ≠ 0 ∧ v.after ≤ text.length + 1) :
    (let value := summarizeIn names boundsAt head
     if value.after = 0 then invalid else checkedTail text level (fun q => summarizeIn names boundsAt (rhs q)) value) =
      summarizeIn names boundsAt (head.bind (readTail text level rhs)) := by
  dsimp only
  have absorb (value : Result) : (if value.after = 0 then invalid else
      checkedTail text level (fun q => summarizeIn names boundsAt (rhs q)) value) =
      checkedTail text level (fun q => summarizeIn names boundsAt (rhs q)) value := by
    split
    · exact (checkedTail_zero_input text level _ (by assumption)).symm
    · rfl
  rw [absorb]
  cases head with
  | none => exact checkedTail_invalid ..
  | some value =>
    exact checkedTail_summary names boundsAt span value (headBounds value rfl).1 (headBounds value rfl).2

theorem checked_term_summary (span : SourceBounds text (fun p v => primary p = some v)) (p : Nat) (bounded : p ≤ text.length + 1) :
    checkedTerm text (fun q => summarizeIn names boundsAt (primary q)) p =
      summarizeIn names boundsAt (readTerm text primary p) := by
  have factors : checkedFactor text (fun q => summarizeIn names boundsAt (primary q)) =
      fun q => summarizeIn names boundsAt (readFactor text primary q) := funext (checked_factor_summary names boundsAt)
  unfold checkedTerm readTerm
  rw [factors]
  apply checkedTail_bind_summary names boundsAt _ (factor_reader_bounds span)
  intro v found
  have range := factor_reader_bounds span p v bounded found
  exact ⟨by omega, range.2⟩

theorem checked_signed_summary (span : SourceBounds text (fun p v => primary p = some v))
    (p : Nat) (bounded : p ≤ text.length + 1) (sign : Bool) :
    checkedSignedTerm text (fun q => summarizeIn names boundsAt (primary q)) p sign =
      summarizeIn names boundsAt (readSignedTerm text primary p sign) := by
  unfold checkedSignedTerm readSignedTerm
  dsimp only
  split
  · rfl
  · rename_i allowed
    have first := skip_bounds text p bounded
    split
    · exact checked_term_summary names boundsAt span _ first.2
    · rename_i possibleSign
      split
      · rfl
      · have start := skip_bounds text (skip text p + 1) (by omega)
        split
        · exact literal_result_summary boundsAt names _ true
        · rw [checked_term_summary names boundsAt span _ start.2]
          have signed : AtLevel text (skip text p) .adding := Classical.not_not.mp possibleSign
          rcases signed with plus | minus
          · simp only [plus, Nat.reduceBEq]
            simpa only [← unary_operator_sign _ false, Bool.false_eq_true, ↓reduceIte] using sign_result_summary boundsAt names (readTerm text primary (skip text (skip text p + 1))) false
          · simp only [minus, Nat.reduceBEq]
            simpa only [← unary_operator_sign _ true, ↓reduceIte] using sign_result_summary boundsAt names (readTerm text primary (skip text (skip text p + 1))) true

theorem checkedTail_right_congr {right other : Nat → Result}
    (agree : ∀ p, p ≤ text.length + 1 → right p = other p) (level : Level) (value : Result) :
    checkedTail text level right value = checkedTail text level other value := by
  have same : foldStep text level right value = foldStep text level other value := by
    simp only [foldStep, levelTokenEnd_eq]
    split
    · rfl
    · split
      · rfl
      · rename_i present
        rw [agree _ (binaryToken_bounds (operatorAfter_sound present).terminal).2.2]
  conv => lhs; rw [checkedTail]
  conv => rhs; rw [checkedTail]
  rw [same]
  split
  · rfl
  · split
    · exact checkedTail_right_congr agree level _
    · rfl
termination_by text.length + 1 - value.after
decreasing_by assumption

theorem checked_expression_summary (span : SourceBounds text (fun p v => primary p = some v))
    (p : Nat) (bounded : p ≤ text.length + 1) (sign : Bool) :
    checkedExpression text (fun q => summarizeIn names boundsAt (primary q)) p sign =
      summarizeIn names boundsAt (readExpression text primary p sign) := by
  unfold checkedExpression readExpression
  rw [checked_signed_summary names boundsAt span p bounded sign]
  dsimp only
  rw [checkedTail_right_congr (fun q bound => checked_term_summary names boundsAt span q bound)]
  apply checkedTail_bind_summary names boundsAt _ (term_reader_bounds span)
  intro v found
  have reading := readSignedTerm_sound (Primary := fun q v => primary q = some v) (fun _ _ _ h => h) sign p v bounded found
  have limits := SignedTermAt.bounds span sign p v bounded reading
  exact ⟨by omega, limits.2⟩

end Silver.ScalarExpression.Native
