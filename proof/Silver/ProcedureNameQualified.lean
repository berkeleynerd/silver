module

public import Silver.ProcedureNameSelectors
public import Silver.ProcedureNameIdentity

@[expose] public section

namespace Silver.Predicate
open Compose

theorem NameBoundary.ofReference {text : Source} {position limit : Nat} {reference : QualifiedNames.Reference}
    (source : QualifiedNames.At text position reference) : NameBoundary text position limit := by
  cases source with
  | bare _ identifier _ | qualified _ identifier _ _ _ => exact .ofIdentifier identifier

/-- The native scanner consumes a complete qualified reference in one step.
A bare production supplies its own no-dot evidence for ordinary spelling. -/
theorem ActualNameFreeTrace.reference {text : Source}
    {position limit targetFirst targetAfter : Nat} {reference : QualifiedNames.Reference}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : QualifiedNames.At text position reference)
    (positionBound : position ≤ text.length + 1) (finishBound : reference.after ≤ limit) :
    ActualNameFreeTrace text limit targetFirst targetAfter reference.after := by
  by_cases qualified : reference.qualifierFirst ≠ 0
  · have step := actualNameStep_qualified (targetFirst := targetFirst) (targetAfter := targetAfter)
      source qualified positionBound finishBound
    have read := QualifiedNames.read_complete source
    have positive : (QualifiedNames.read text position).after ≠ 0 := by
      rw [read]
      cases source with
      | bare _ identifier _ | qualified _ _ _ _ identifier =>
          have := (Named.identifier_bounds identifier).2.2.1
          dsimp only
          omega
    have advance := (QualifiedNames.read_success text position positionBound positive).2.2.1
    rw [read] at advance
    cases trace with
    | done => omega
    | step _ _ _ _ rest => simpa only [step] using rest
  · cases source with
    | bare positive identifier bare =>
        have start := QualifiedNames.skip_bounds text position positionBound
        have advance := (Named.identifier_bounds identifier).2.2.1
        dsimp only at finishBound
        exact (trace.identifier (first := QualifiedNames.skip text position) (by omega) rfl
          (Nat.ne_of_gt positive) identifier finishBound (.inr bare)).2
    | qualified positive => exact False.elim (qualified (Nat.ne_of_gt positive))

theorem scalarLookupFrom_qualifier {text : Source} {names : ScalarExpression.Environment}
    {first after count index qualifierFirst qualifierAfter : Nat}
    (found : ScalarExpression.lookupFrom text names first after count qualifierFirst qualifierAfter = index)
    (positive : index ≠ 0) :
    QualifiedNames.qualifierMatches text (ScalarExpression.binding names index).qualifierFirst
      (ScalarExpression.binding names index).qualifierAfter qualifierFirst qualifierAfter = true := by
  induction count with
  | zero => exact False.elim (positive found.symm)
  | succ count ih =>
      rw [ScalarExpression.lookupFrom] at found
      split at found
      · exact False.elim (positive found.symm)
      · split at found
        · rename_i matching
          cases found
          simp only [Bool.and_eq_true] at matching
          exact matching.2
        · exact ih found

theorem scalarLookup_qualified_ne_bare {text : Source} {names : ScalarExpression.Environment}
    {first after qualifierFirst qualifierAfter targetFirst targetAfter index target : Nat}
    (qualified : qualifierFirst ≠ 0)
    (found : ScalarExpression.lookup text names first after qualifierFirst qualifierAfter = index)
    (targetFound : ScalarExpression.lookup text names targetFirst targetAfter = target)
    (targetPositive : target ≠ 0) : index ≠ target := by
  intro same
  rw [same] at found
  have left := scalarLookupFrom_qualifier found targetPositive
  have right := scalarLookupFrom_qualifier targetFound targetPositive
  simp only [QualifiedNames.qualifierMatches, qualified, ite_false, Bool.and_eq_true,
    decide_eq_true_eq] at left
  simp only [QualifiedNames.qualifierMatches, ite_true, beq_iff_eq] at right
  omega

theorem booleanLookupFrom_qualifier {text : Source} {names : BooleanBindings.Environment}
    {first after count index qualifierFirst qualifierAfter : Nat}
    (found : BooleanBindings.lookupFrom text names first after count qualifierFirst qualifierAfter = index)
    (positive : index ≠ 0) :
    QualifiedNames.qualifierMatches text (BooleanBindings.binding names index).qualifierFirst
      (BooleanBindings.binding names index).qualifierAfter qualifierFirst qualifierAfter = true := by
  induction count with
  | zero => exact False.elim (positive found.symm)
  | succ count ih =>
      rw [BooleanBindings.lookupFrom] at found
      split at found
      · exact False.elim (positive found.symm)
      · split at found
        · rename_i matching
          cases found
          simp only [Bool.and_eq_true] at matching
          exact matching.2
        · exact ih found

theorem booleanLookup_qualified_ne_bare {text : Source} {names : BooleanBindings.Environment}
    {first after qualifierFirst qualifierAfter targetFirst targetAfter index target : Nat}
    (qualified : qualifierFirst ≠ 0)
    (found : BooleanBindings.lookup text names first after qualifierFirst qualifierAfter = index)
    (targetFound : BooleanBindings.lookup text names targetFirst targetAfter = target)
    (targetPositive : target ≠ 0) : index ≠ target := by
  intro same
  rw [same] at found
  have left := booleanLookupFrom_qualifier found targetPositive
  have right := booleanLookupFrom_qualifier targetFound targetPositive
  simp only [QualifiedNames.qualifierMatches, qualified, ite_false, Bool.and_eq_true,
    decide_eq_true_eq] at left
  simp only [QualifiedNames.qualifierMatches, ite_true, beq_iff_eq] at right
  omega

end Silver.Predicate
