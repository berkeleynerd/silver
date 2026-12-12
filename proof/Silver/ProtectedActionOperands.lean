module

public import Silver.ScalarCallMixedOperands

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

/-- Restrict the existing expression trees before interpreting them. This
checks both operands of a short-circuit operator and both arms of a conditional,
independent of the values seen by any caller. -/
def actionInteger : IntegerOperand → Bool
  | .existing expression => scalarExpression expression
  | .unary _ term => actionInteger term
  | .binary _ left right => actionInteger left && actionInteger right
  | .call _ | .indexed .. => false

def actionBoolean : BooleanOperand → Bool
  | .existing condition => scalarCondition condition
  | .scalarCompare _ left right => actionInteger left && actionInteger right
  | .grouped term | .negated term => actionBoolean term
  | .shortCircuit _ left right | .eager _ left right => actionBoolean left && actionBoolean right
  | .call _ | .indexed .. | .textCompare _ => false

def actionExpression (expression : ReadExpression) : Bool :=
  expression.nested.isEmpty && match expression.term with
    | .integer term => actionInteger term
    | .boolean term => actionBoolean term
    | .array .. => false

theorem actionInteger_call_free {term : IntegerOperand} (allowed : actionInteger term = true) :
    term.calls = [] := by
  induction term with
  | existing => rfl
  | call | indexed => contradiction
  | unary _ _ ih => exact ih allowed
  | binary _ _ _ left right =>
    have both := Bool.and_eq_true_iff.mp allowed
    simp only [IntegerOperand.calls, left both.1, right both.2, List.nil_append]

theorem actionBoolean_call_free {term : BooleanOperand} (allowed : actionBoolean term = true) :
    term.calls = [] := by
  induction term with
  | existing => rfl
  | call | indexed | textCompare => contradiction
  | scalarCompare =>
    have both := Bool.and_eq_true_iff.mp allowed
    simp only [BooleanOperand.calls, actionInteger_call_free both.1, actionInteger_call_free both.2, List.nil_append]
  | grouped _ ih | negated _ ih => exact ih allowed
  | shortCircuit _ _ _ left right | eager _ _ _ left right =>
    have both := Bool.and_eq_true_iff.mp allowed
    simp only [BooleanOperand.calls, left both.1, right both.2, List.nil_append]

end Silver.Packages.ProtectedObjects
