module

public import Silver.ScalarInitializerFlatCellOperators

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.FlatReader.StaticCalls
open Precedence

private theorem step_dynamic {t factor term v outer} (d : v.isStatic = false) :
    (groupStep t factor term v outer).isStatic = false := by
  simp only [groupStep]
  split
  · rfl
  · split
    · exact close_dynamic _ d
    · split
      · rfl
      · exact tail_dynamic (tail_dynamic (close_dynamic _ d))

private theorem group_dynamic {t factor term} (n : Nat) {v : FullResult} (d : v.isStatic = false) :
    (groupTail t factor term n v).isStatic = false := by
  induction n generalizing v with
  | zero => exact step_dynamic d
  | succ n ih =>
    simp only [groupTail]
    split
    · exact step_dynamic d
    · exact ih (step_dynamic d)

theorem step_at {t k left right} (read : At t k left right) (spans : From false t k right right)
    {a b : FullResult} (h : Related a b) (cursor : CursorFrom t k b.after) (outer : Bool) :
    Related (groupStep t (factor t left) (term t left) a outer) (groupStep t (factor t right) (term t right) b outer) := by
  cases h with
  | dynamic x y => exact .dynamic (step_dynamic x) (step_dynamic y)
  | fields eq =>
    have ends := congrArg Result.after eq
    have close : (fullCloseResult t a).toResult = (fullCloseResult t b).toResult := congrArg (closeResult t) eq
    have closed := (Matches.identical (e := false) b cursor).close
    have prod := tail_at (factor_at read) (Matches.factorAt spans) (.fields close) closed.cursor .multiplying
    have ps := Matches.tailAt (Matches.factorAt spans) closed .multiplying
    simp only [groupStep, ends, show (fullCloseResult t a).after = (fullCloseResult t b).after from congrArg Result.after close]
    split
    · exact .fields rfl
    · split
      · exact .fields close
      · exact guarded_tail (term_at read spans) (Matches.termAt spans) prod ps.cursor .adding

theorem group_tail_at {t k left right} (read : At t k left right) (spans : From false t k right right)
    {a b : FullResult} (h : Related a b) (cursor : CursorFrom t k b.after) (n : Nat) :
    Related (groupTail t (factor t left) (term t left) n a) (groupTail t (factor t right) (term t right) n b) := by
  induction n generalizing a b with
  | zero => exact step_at read spans h cursor false
  | succ n ih =>
    cases step_at read spans h cursor true with
    | dynamic x y =>
      simp only [groupTail]
      exact .dynamic (by split; exact x; exact group_dynamic _ x) (by split; exact y; exact group_dynamic _ y)
    | fields eq =>
      have ends := congrArg Result.after eq
      have reach := (Matches.groupStepAt spans (Matches.identical b cursor) true).cursor
      simp only [groupTail, ends]
      split
      · exact .fields eq
      · exact ih (.fields eq) reach

theorem group_at {t k left right} (read : At t k left right) (spans : From false t k right right)
    (p : Nat) (low : k ≤ p) (within : p ≤ t.length + 1) :
    Related (group t (factor t left) (term t left) (fun q => expression t left q true) p within)
      (group t (factor t right) (term t right) (fun q => expression t right q true) p within) := by
  have pos := openings_bounds t p 0 within
  have start := Nat.le_trans low pos.1
  have inner := expression_at read spans _ start pos.2.1 true
  cases inner with
  | dynamic x y =>
    simp only [group]
    exact .dynamic (by split; rfl; exact group_dynamic _ x) (by split; rfl; exact group_dynamic _ y)
  | fields eq =>
    have ends := congrArg Result.after eq
    have reach := (Matches.expressionAt spans _ start pos.2.1 true).cursor
    simp only [group, ends]
    split
    · exact .fields rfl
    · exact group_tail_at read spans (.fields eq) reach _

end Silver.ScalarExpression.Native.OutputReader.FlatReader.StaticCalls
