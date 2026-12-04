module

public import Silver.ScalarCallReachedScalar
public import Silver.PredicateScalarGuardMeaning

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate

/-- Only an original bare refinable name can be the target of Scalar_Condition.
A call anywhere in the operand prevents that operand from being a bare name. -/
def operandTarget (ctx : ParseContext) (term : IntegerOperand) : Nat :=
  match term.callFree with
  | none => 0
  | some e => guardTarget ctx e

private theorem erased_static (term : IntegerOperand) (names : Integer.Mutability) {e : Integer.Expr}
    (erased : term.callFree = some e) : term.isStatic names = e.isStatic names := by
  induction term generalizing e with
  | existing => cases erased; rfl
  | call => contradiction
  | indexed _ _ _ =>
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp erased
    rfl
  | unary op _ ih =>
    obtain ⟨inner, found, rfl⟩ := Option.map_eq_some_iff.mp erased
    have child := ih (e := inner) found
    cases op <;> exact child
  | binary op _ _ ihl ihr =>
    obtain ⟨first, left, tail⟩ := Option.bind_eq_some_iff.mp erased
    obtain ⟨second, right, rfl⟩ := Option.map_eq_some_iff.mp tail
    have a := ihl (e := first) left
    have b := ihr (e := second) right
    cases op <;> simp only [IntegerOperand.isStatic, BinaryOperator.expression, Integer.Expr.isStatic, a, b]

private theorem called_nonstatic (term : IntegerOperand) (names : Integer.Mutability)
    (called : term.callFree = none) : term.isStatic names = false := by
  cases h : term.calls with
  | nil =>
    obtain ⟨_, e⟩ := term.callFree_iff.mpr h
    simp [called] at e
  | cons key rest => exact term.call_nonstatic names (key := key) (by simp [h])

/-- Select the left target first, then the right target with the swapped
comparison. A static singleton threshold is required on the opposite side. -/
def selectedFlow (facts : ActiveFlow) (op : Integer.Comparison) (l r : Nat) (ls rs : Bool)
    (lo hi : Integer.Interval) (truth : Bool) : ActiveFlow :=
  if l ≠ 0 ∧ rs = true ∧ hi.lower = hi.upper then facts.refine l op hi.lower truth
  else if r ≠ 0 ∧ ls = true ∧ lo.lower = lo.upper then facts.refine r op.swap lo.lower truth
  else facts

theorem selected_comparison (ctx : ParseContext) (facts : ActiveFlow) (op : Integer.Comparison)
    (left right : IntegerOperand) (lo hi : Integer.Interval) (truth : Bool) :
    selectedFlow facts op (operandTarget ctx left) (operandTarget ctx right)
      (left.isStatic ctx.analysis.static) (right.isStatic ctx.analysis.static) lo hi truth =
      comparisonBranch ctx facts op left right lo hi truth := by
  cases a : left.callFree with
  | none => simp [comparisonBranch, operandTarget, selectedFlow, a, called_nonstatic _ _ a]
  | some first =>
    cases b : right.callFree with
    | none => simp [comparisonBranch, operandTarget, selectedFlow, a, b, called_nonstatic _ _ b]
    | some second =>
      simp only [comparisonBranch, operandTarget, a, b, selectedFlow, erased_static _ _ a, erased_static _ _ b,
        guardCandidate_target]
      split <;> rename_i choice
      · simp [choice]
      · split <;> simp_all

/-- Interpret both selected path fields of the physical scalar helper.
The two target facts concern the actual source spans at the two reader entries. -/
theorem physical_scalar_branch (text : Source) (ctx : ParseContext) (p q : Nat) (facts : ActiveFlow)
    (l r : ScalarExpression.Result) (op : Comparison) (left right : IntegerOperand) (truth : Bool)
    (lt : bareTarget text ctx p l.after = operandTarget ctx left)
    (rt : bareTarget text ctx q r.after = operandTarget ctx right)
    (ls : l.isStatic = left.isStatic ctx.analysis.static)
    (rs : r.isStatic = right.isStatic ctx.analysis.static) :
    (if truth then (Predicate.scalarCondition text ctx p q facts l r op).whenTrue
     else (Predicate.scalarCondition text ctx p q facts l r op).whenFalse) =
      comparisonBranch ctx facts op.toInteger left right l.bounds r.bounds truth := by
  rw [← selected_comparison]
  by_cases chooseLeft : operandTarget ctx left ≠ 0 ∧ right.isStatic ctx.analysis.static = true ∧
      r.bounds.lower = r.bounds.upper
  · cases truth <;> simp [Predicate.scalarCondition, selectedFlow, lt, rs, chooseLeft]
  · by_cases chooseRight : operandTarget ctx right ≠ 0 ∧ left.isStatic ctx.analysis.static = true ∧
        l.bounds.lower = l.bounds.upper
    · cases truth <;> simp [Predicate.scalarCondition, selectedFlow, lt, rt, ls, rs, chooseLeft, chooseRight]
    · cases truth <;> simp [Predicate.scalarCondition, selectedFlow, lt, rt, ls, rs, chooseLeft, chooseRight, ActiveFlow.refine]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
