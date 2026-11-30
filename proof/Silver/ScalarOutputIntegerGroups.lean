module

public import Silver.ScalarOutputIntegerPhases
public import Silver.ScalarPrecedenceReaderGroups

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader
open Precedence

def Agree (text : Source) (left right : Nat → Result) : Prop :=
  ∀ p, p ≤ text.length + 1 → left p = right p

theorem factor_congr {text left right} (same : Agree text left right) : Agree text (checkedFactor text left) (checkedFactor text right) := by
  intro p bound
  unfold checkedFactor
  dsimp only
  split
  · exact same _ bound
  · rename_i present
    rw [same _ (wordAfter_sound present).bounds.2]

theorem term_congr {text left right} (same : Agree text left right) : Agree text (checkedTerm text left) (checkedTerm text right) := by
  intro p bound
  unfold checkedTerm
  dsimp only
  rw [factor_congr same p bound]
  split
  · rfl
  · exact checkedTail_right_congr (factor_congr same) _ _

theorem signed_congr {text left right} (same : Agree text left right) (sign : Bool) {p} (bound : p ≤ text.length + 1) :
    checkedSignedTerm text left p sign = checkedSignedTerm text right p sign := by
  unfold checkedSignedTerm
  dsimp only
  split
  · rfl
  · rename_i first
    split
    · exact term_congr same _ (skip_bounds text p bound).2
    · split
      · rfl
      · split
        · rfl
        · rw [term_congr same _ (skip_bounds text (skip text p + 1) (by omega)).2]

theorem expression_summary {text : Source} {syntaxAt : Nat → Option Parsed} {primary : Nat → FullResult}
    (names : Environment) (boundsAt : Integer.Ranges) (span : SourceBounds text (fun p v => syntaxAt p = some v))
    (actual : Agree text (fun q => (primary q).toResult) (fun q => summarizeIn names boundsAt (syntaxAt q)))
    (p : Nat) (bound : p ≤ text.length + 1) (sign : Bool) :
    (expression text primary p sign).toResult = summarizeIn names boundsAt (readExpression text syntaxAt p sign) := by
  rw [expression_projection, ← checked_expression_summary names boundsAt span p bound sign]
  unfold checkedExpression
  dsimp only
  rw [signed_congr actual sign bound]
  split
  · rfl
  · exact checkedTail_right_congr (term_congr actual) _ _

def groupStep (text : Source) (factor term : Nat → FullResult) (value : FullResult) (outer : Bool) : FullResult :=
  let closed := fullCloseResult text value
  if value.after = 0 ∨ closed.after = 0 then fullInvalid
  else if !outer then closed
  else
    let product := tail text .multiplying factor closed
    if product.after = 0 then fullInvalid else tail text .adding term product

def groupTail (text : Source) (factor term : Nat → FullResult) : Nat → FullResult → FullResult
  | 0, value => groupStep text factor term value false
  | count + 1, value =>
    let next := groupStep text factor term value true
    if next.after = 0 then next else groupTail text factor term count next

theorem groupStep_projection (text factor term value outer) :
    (groupStep text factor term value outer).toResult =
      checkedGroupStep text (fun q => (factor q).toResult) (fun q => (term q).toResult) value.toResult outer := by
  unfold groupStep checkedGroupStep
  simp only [← fullClose_projection, ← tail_projection]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

theorem groupTail_projection (text factor term count value) :
    (groupTail text factor term count value).toResult =
      checkedGroupTail text (fun q => (factor q).toResult) (fun q => (term q).toResult) count value.toResult := by
  induction count generalizing value with
  | zero => exact groupStep_projection text factor term value false
  | succ count ih =>
    simp only [groupTail, checkedGroupTail, ← groupStep_projection]
    split
    · rfl
    · exact ih _

theorem groupTail_zero_input {text factor term count value} (zero : value.after = 0) :
    groupTail text factor term count value = fullInvalid := by
  have failed (outer : Bool) : groupStep text factor term value outer = fullInvalid := by
    simp [groupStep, zero]
  cases count <;> simp [groupTail, failed, fullInvalid, invalid]

theorem checkedGroupTail_congr {text factors otherFactors terms otherTerms}
    (factorEq : Agree text factors otherFactors) (termEq : Agree text terms otherTerms) (count value) :
    checkedGroupTail text factors terms count value = checkedGroupTail text otherFactors otherTerms count value := by
  have step (v : Result) (outer : Bool) :
      checkedGroupStep text factors terms v outer = checkedGroupStep text otherFactors otherTerms v outer := by
    simp only [checkedGroupStep, checkedTail_right_congr factorEq .multiplying, checkedTail_right_congr termEq .adding]
  induction count generalizing value with
  | zero => exact step _ _
  | succ count ih =>
    simp only [checkedGroupTail, step]
    split
    · rfl
    · exact ih _

/-- Execute the opening run and then close from the inner full result.
All effects acquired by calls in the inner expression or a resumed outer
operator are represented by the full group continuation. -/
def group (text : Source) (factor term inner : Nat → FullResult) (p : Nat) (bound : p ≤ text.length + 1) : FullResult :=
  let opens := openings text p 0 bound
  let value := inner opens.position
  if value.after = 0 then fullInvalid else groupTail text factor term opens.additional value

theorem group_projection (text factor term inner p bound) :
    (group text factor term inner p bound).toResult =
      let opens := openings text p 0 bound
      checkedGroupTail text (fun q => (factor q).toResult) (fun q => (term q).toResult)
        opens.additional (inner opens.position).toResult := by
  unfold group
  dsimp only
  rw [← groupTail_projection]
  split
  · rw [groupTail_zero_input (by assumption)]
  · rfl

/-- Recover the existing source grouping law at all legal opening cursors
while preserving the full returned result in the executable reader. -/
theorem group_summary {text : Source} {atoms : AtomReader Mode} (leaf : LeafCalls text atoms)
    (mode : Mode) (names : Environment) (boundsAt : Integer.Ranges) (p : Nat) (bound : p ≤ text.length + 1)
    (primary inner : Nat → FullResult)
    (heads : Agree text (fun q => (primary q).toResult) (fun q => summarizeIn names boundsAt (fullPrimary text atoms mode q)))
    (inside : (inner (openings text p 0 bound).position).toResult =
      summarizeIn names boundsAt (fullChild text atoms mode (openings text p 0 bound).position)) :
    (group text (factor text primary) (term text primary) inner p bound).toResult =
      closeResult text (summarizeIn names boundsAt (fullChild text atoms mode p)) := by
  rw [group_projection]
  dsimp only
  rw [inside]
  simp only [factor_projection, term_projection]
  rw [checkedGroupTail_congr (factor_congr heads) (term_congr heads)]
  exact groupedRead_correct leaf mode names boundsAt p bound

end Silver.ScalarExpression.Native.OutputReader
