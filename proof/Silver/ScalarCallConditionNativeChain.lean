module

public import Silver.ScalarCallConditionNativeTail

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects

def prior (operator : ChainKind) (chained : Bool) : Option ChainKind :=
  if chained then some operator else none

private theorem prefix_test (text : Source) (start after : Nat) (operator selected : ChainKind) (chained : Bool) :
    ((chained && operator != selected) || XorSpan.prefix.eval text selected start after 0 0) =
      !chainPrefixAllowed text start after (prior operator chained) selected := by
  cases chained <;> cases operator <;> cases selected <;> cases test : xorFree text start after <;>
    simp [XorSpan.eval, chainPrefixAllowed, prior, test] <;> decide

private theorem right_test (text : Source) (first after : Nat) (op : ChainKind) :
    XorSpan.rhs.eval text op 0 0 first after = !chainRightAllowed text first after op := by
  cases op <;> cases test : xorFree text first after <;> simp [XorSpan.eval, chainRightAllowed, test] <;> decide

/-- Equations are needed only on actually visited source operands, including
the finite valid prefixes of a subsequently rejected chain. -/
inductive Visit (g : ConditionGrammar text) (start : Nat) (incoming : ActiveFlow)
    (initial : ConditionReading) (first : ChainKind) (chained : Bool) :
    ChainKind → Bool → ConditionReading → Prop
  | entry : Visit g start incoming initial first chained first chained initial
  | next {operator seen left next op right} :
      Visit g start incoming initial first chained operator seen left →
      (logical text).read left.original.after = some (next, op) →
      chainPrefixAllowed text start left.original.after (prior operator seen) op = true →
      g.read (chainContext left.result op incoming) next = some right →
      chainRightAllowed text next right.original.after op = true →
      Visit g start incoming initial first chained op true (left.join right op incoming)

structure VisitedEquations (frame : Frame) (origin : ReadEffects.Context) (g : ConditionGrammar frame.text)
    (relation : Relation) (tail : Tail) (start : Nat) (incoming : ActiveFlow) (count : Nat)
    (initial : ConditionReading) (first : ChainKind) (chained : Bool) : Prop where
  step : ∀ {op seen left}, Visit g start incoming initial first chained op seen left →
    tail frame (accepted origin count left) op seen incoming start =
      tailBody.eval relation tail frame (accepted origin count left) op seen incoming start
  relation : ∀ {op seen left next selected}, Visit g start incoming initial first chained op seen left →
    (logical frame.text).read left.original.after = some (next, selected) →
    chainPrefixAllowed frame.text start left.original.after (prior op seen) selected = true →
    let flow := chainContext left.result selected incoming
    relation frame next flow = project origin flow (g.read flow next)

/-- The grouping/short circuit/eager choices, both zero checks, both xor spans
and every recursive aggregate are taken from the rendered expression function. -/
theorem visited_tail {frame origin g relation tail start incoming count initial first chained}
    (source : VisitedEquations frame origin g relation tail start incoming count initial first chained)
    {op seen left} (visit : Visit g start incoming initial first chained op seen left)
    (positive : 0 < left.original.after) (bound : left.original.after ≤ frame.text.length + 1) :
    TailResult origin count (tail frame (accepted origin count left) op seen incoming start)
      (readReachedTail frame.text g.read start incoming (prior op seen) left) := by
  rw [source.step visit, readReachedTail]
  simp only [TailBody.eval, accepted, ConditionReading.result, Nat.ne_of_gt positive, ↓reduceIte]
  rw [logical_eq]
  cases select : chainOperator frame.text left.original.after with
  | none => rfl
  | some selected =>
    let next := chainAfter frame.text left.original.after selected
    have mark : (logical frame.text).read left.original.after = some (next, selected) := by
      rw [logical_eq, select]; rfl
    have limits := (logical frame.text).bounds bound (((logical frame.text).recognizes bound).mp mark)
    have nextPositive : next ≠ 0 := Nat.ne_of_gt (Nat.lt_trans positive limits.1)
    simp only [Option.map_some, prefix_test]
    cases permitted : chainPrefixAllowed frame.text start left.original.after (prior op seen) selected with
    | false => exact ⟨_, rfl⟩
    | true =>
      let flow := chainContext left.result selected incoming
      have rightRead := source.relation visit mark permitted
      have selectedFlow := tail_rightFlow (accepted origin count left) selected incoming
      simp only [accepted, ConditionReading.result] at selectedFlow
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, show chainAfter frame.text left.original.after selected = next from rfl,
        nextPositive, selectedFlow] 
      cases read : g.read flow next with
      | none =>
        change relation frame next flow = project origin flow (g.read flow next) at rightRead
        rw [read] at rightRead
        simp only [project] at rightRead
        simp only [flow, ConditionReading.result] at read rightRead
        rw [read, rightRead]
        exact ⟨_, rfl⟩
      | some right =>
        have child := g.bounds limits.2 ((g.recognizes limits.2).mp read)
        have positiveRight : right.original.after ≠ 0 := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_trans positive limits.1) child.1)
        have smaller : frame.text.length + 1 - right.original.after < frame.text.length + 1 - left.original.after := by omega
        change relation frame next flow = project origin flow (g.read flow next) at rightRead
        rw [read] at rightRead
        change relation frame next flow = accepted origin flow.count right at rightRead
        have recursive (ok : chainRightAllowed frame.text next right.original.after selected = true) :=
          visited_tail source (Visit.next visit mark permitted read ok)
            (show 0 < (left.join right selected incoming).original.after from Nat.pos_of_ne_zero positiveRight) child.2
        simp only [flow, ConditionReading.result] at read rightRead
        rw [read, rightRead]
        simp only [accepted, ConditionReading.result, positiveRight, right_test]
        cases ok : chainRightAllowed frame.text next right.original.after selected with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          exact ⟨_, rfl⟩
        | true =>
          have done := recursive ok
          simp only [prior, ↓reduceIte] at done
          simp only [Bool.not_true, ↓reduceIte, smaller]
          rw [← tail_combined origin left right count flow.count selected incoming] at done
          exact done
termination_by frame.text.length + 1 - left.original.after
decreasing_by assumption

theorem condition_projection {frame : Frame} (origin : ReadEffects.Context) (g : ConditionGrammar frame.text)
    (relation : Relation) (tail : Tail) (position : Nat) (facts : ActiveFlow)
    (bound : position ≤ frame.text.length + 1)
    (head : relation frame position facts = project origin facts (g.read facts position))
    (visited : ∀ r, g.read facts position = some r →
      VisitedEquations frame origin g relation tail position facts facts.count r .shortAnd false) :
    conditionBody.eval relation tail frame position facts = project origin facts ((conditionChain g).read facts position) := by
  cases read : g.read facts position with
  | none => simp [ConditionBody.eval, head, read, conditionChain, project, invalid, invalidCondition, conditionBody, Exit.eval]
  | some left =>
    have limits := g.bounds bound ((g.recognizes bound).mp read)
    have positive : 0 < left.original.after := Nat.lt_of_le_of_lt (Nat.zero_le _) limits.1
    have checked := visited_tail (visited left read) .entry positive limits.2
    simp only [ConditionBody.eval, conditionBody, head, read, project, accepted, ConditionReading.result,
      Nat.ne_of_gt positive, ↓reduceIte, conditionChain, Option.bind_some, prior, Bool.false_eq_true] at checked ⊢
    cases final : readReachedTail frame.text g.read position facts none left with
    | none =>
      rw [final] at checked
      obtain ⟨failed, same⟩ := checked
      simp [same, invalid, invalidCondition, Exit.eval]
    | some r =>
      rw [final] at checked
      change _ = accepted origin facts.count r at checked
      have tailSpan := (readReachedTail_sound limits.2 final).complete limits.2
      have nonzero : r.original.after ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le positive tailSpan.2.1)
      simp [checked, accepted, ConditionReading.result, nonzero, Exit.eval]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative

