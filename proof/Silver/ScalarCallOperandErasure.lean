module

public import Silver.ScalarCallIntegerOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Integer

def UnaryOperator.expression : UnaryOperator → Integer.Expr → Integer.Expr
  | .positive => .positive | .negative => .negative | .absolute => .absolute | .grouped => .parenthesized

def BinaryOperator.expression : BinaryOperator → Integer.Expr → Integer.Expr → Integer.Expr
  | .add => .add | .subtract => .subtract | .multiply => .multiply
  | .divide => .divide | .modulo => .modulo | .remainder => .remainder

def IntegerOperand.callFree : IntegerOperand → Option Integer.Expr
  | .existing expression => some expression
  | .call _ => none
  | .indexed array index => index.callFree.map (.indexed array)
  | .unary op value => value.callFree.map op.expression
  | .binary op left right => left.callFree.bind fun l => right.callFree.map (op.expression l)

theorem IntegerOperand.callFree_iff (term : IntegerOperand) :
    (∃ expression, term.callFree = some expression) ↔ term.calls = [] := by
  induction term with
  | existing | call => simp [callFree, calls]
  | indexed _ _ ih | unary _ _ ih => simp only [callFree, calls, Option.map_eq_some_iff, ← ih]; grind only
  | binary _ _ _ ihl ihr =>
    simp only [callFree, calls, List.append_eq_nil_iff, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      ← ihl, ← ihr]
    grind only

theorem IntegerOperand.callFree_agrees {term : IntegerOperand} {plain : Integer.Expr}
    (source : term.callFree = some plain) (checker : Checker) (evaluator : Evaluator)
    (flow : Predicate.Flow) (state : State) (names : Mutability) :
    term.infer checker flow = plain.infer flow.scalars ∧
      term.evaluate evaluator state = plain.checkedEvaluate state.integers ∧
      term.isStatic names = plain.isStatic names := by
  induction term generalizing plain with
  | existing expression => cases source; exact ⟨rfl, rfl, rfl⟩
  | call => contradiction
  | indexed array index ih =>
    obtain ⟨sub, present, rfl⟩ := Option.map_eq_some_iff.mp source
    have subscript := ih present
    simp only [infer, Integer.Expr.infer, evaluate, Integer.Expr.checkedEvaluate, isStatic, Integer.Expr.isStatic,
      subscript.1, subscript.2.1, and_self]
  | unary op value ih =>
    obtain ⟨e, present, rfl⟩ := Option.map_eq_some_iff.mp source
    have child := ih present
    cases op <;> simp [infer, evaluate, isStatic, UnaryOperator.expression, Integer.Expr.infer,
      Integer.Expr.checkedEvaluate, Integer.Expr.isStatic, child.1, child.2.1, child.2.2] <;>
      constructor <;> first | rfl | (cases e.infer flow.scalars <;> rfl) |
        (cases e.checkedEvaluate state.integers <;> rfl)
  | binary op left right ihl ihr =>
    obtain ⟨l, foundL, remaining⟩ := Option.bind_eq_some_iff.mp source
    obtain ⟨r, foundR, rfl⟩ := Option.map_eq_some_iff.mp remaining
    have first := ihl foundL
    have second := ihr foundR
    cases op <;> simp [infer, evaluate, isStatic, BinaryOperator.expression, BinaryOperator.check,
      Integer.Expr.infer, Integer.Expr.checkedEvaluate, Integer.Expr.isStatic,
      first.1, first.2.1, first.2.2, second.1, second.2.1, second.2.2] <;> rfl

end Silver.ScalarFunctions.Occurrence
