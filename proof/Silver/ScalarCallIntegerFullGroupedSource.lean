module

public import Silver.ScalarCallIntegerFullGroupRuns

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Compose Predicate ScalarExpression ScalarExpression.Native ScalarExpression.Precedence

private theorem closeRun_from {α : Type} {text : Source} (read : Nat → α) (close resume : α → α)
    (lower : Nat)
    (atOpening : ∀ {p q}, lower ≤ p → p ≤ text.length + 1 → SymbolAt text p 40 q →
      read p = resume (close (read q)))
    (p count : Nat) (started : lower ≤ p) (bounded : p ≤ text.length + 1) :
    let run := openings text p count bounded
    closeRun close resume run.additional (read run.position) = closeRun close resume count (read p) := by
  rw [openings]
  dsimp only
  split
  · rename_i found
    have span := symbol_bounds bounded found
    rw [closeRun_from read close resume lower atOpening _ (count + 1) (by omega) span.2,
      closeRun, ← atOpening started bounded (symbolAt_iff.mpr ⟨rfl, found⟩)]
  · rfl
termination_by text.length + 1 - p
decreasing_by
  have := symbol_bounds bounded (show symbol text p 40 ≠ 0 by assumption)
  omega

theorem groups_at_opening {text : Source} (atom child : Grammar text IntegerOperand)
    {p q : Nat} (_bounded : p ≤ text.length + 1) (opening : SymbolAt text p 40 q) :
    (groups atom child (IntegerOperand.unary .grouped)).read (skip text p) = closeParsed text (child.read q) := by
  have fixed : skip text (skip text p) = skip text p := QualifiedNames.skip_idempotent text p
  have present : symbol text (skip text p) 40 = q := by
    simpa only [symbol, fixed] using (symbolAt_iff.mp opening).1
  have nonzero : q ≠ 0 := (symbolAt_iff.mp opening).2
  simp only [groups, present, nonzero, ↓reduceIte, closeParsed]

/-- The mixed grammar's opening equation keeps its occurrence tables and
read masks, as well as each arithmetic intermediate check. -/
theorem opening_source {file : OriginalFile} (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (atom child : Grammar file.prefixBytes IntegerOperand)
    (original : (groups atom child (IntegerOperand.unary .grouped)).Original
      (callerAt origin.names) ExpressionActual.integer)
    {p q : Nat} (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (opening : SymbolAt file.prefixBytes p 40 q) (sign : Bool) :
    let primary := groups atom child (IntegerOperand.unary .grouped)
    let results := fun r => integerResult origin bodies flow (primary.read r)
    integerResult origin bodies flow ((integers primary sign).read p) =
      resumeFull file.prefixBytes (OutputReader.factor file.prefixBytes results)
        (OutputReader.term file.prefixBytes results)
        (fullCloseResult file.prefixBytes (integerResult origin bodies flow (child.read q))) := by
  dsimp only
  rw [← expression_projection origin bodies flow _ original started bounded sign]
  apply expression_opening _ _ _ opening
  rw [groups_at_opening atom child bounded opening]
  apply Eq.symm
  apply close_projection
  intro v found
  have qBound : q ≤ file.prefixBytes.length + 1 := by
    rw [opening.2.2.2]
    exact Nat.add_le_add_right opening.2.1 1
  have span := child.bounds qBound ((child.recognizes qBound).mp found)
  omega

/-- The compressed native opening run equals the original mixed grouping
grammar. Its child equation is used only at original cursors in this unit. -/
theorem grouped_source {file : OriginalFile} (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (atom child : Grammar file.prefixBytes IntegerOperand)
    (original : (groups atom child (IntegerOperand.unary .grouped)).Original
      (callerAt origin.names) ExpressionActual.integer)
    (ordinary : ∀ p, file.first ≤ p → p ≤ file.prefixBytes.length + 1 →
      integerResult origin bodies flow (child.read p) =
        integerResult origin bodies flow ((integers (groups atom child (IntegerOperand.unary .grouped)) true).read p))
    (p : Nat) (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) :
    let primary := groups atom child (IntegerOperand.unary .grouped)
    let results := fun r => integerResult origin bodies flow (primary.read r)
    let run := openings file.prefixBytes p 0 bounded
    OutputReader.groupTail file.prefixBytes (OutputReader.factor file.prefixBytes results)
      (OutputReader.term file.prefixBytes results) run.additional
      (integerResult origin bodies flow (child.read run.position)) =
        fullCloseResult file.prefixBytes (integerResult origin bodies flow (child.read p)) := by
  dsimp only
  rw [group_tail_closeRun]
  refine closeRun_from (text := file.prefixBytes)
    (fun q => integerResult origin bodies flow (child.read q)) (fullCloseResult file.prefixBytes) _
    file.first ?_ p 0 started bounded
  intro first after atStart before opening
  rw [ordinary first atStart before]
  exact opening_source origin bodies flow atom child original atStart before opening true

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
