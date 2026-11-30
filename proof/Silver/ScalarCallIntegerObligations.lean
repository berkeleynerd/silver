module

public import Silver.ScalarCallIntegerOperands
public import Silver.PredicateObligations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Integer

/-- A call contributes its actual-argument schemas at this exact incoming
flow. The recursive occurrence collector instantiates this interface. -/
abbrev CallObligations := Predicate.Flow → Key → List Predicate.Obligation

def CallObligations.Complete (calls : CallObligations) (checker : Checker) : Prop :=
  ∀ flow key domain, checker flow key = some domain →
    Predicate.discharged (calls flow key) = true

def UnaryOperator.obligations : UnaryOperator → Option Interval → List Obligation
  | .positive, _ | .grouped, _ => []
  | .negative, bounds => [unaryObligation .negate bounds]
  | .absolute, bounds => [unaryObligation .absolute bounds]

def BinaryOperator.obligation : BinaryOperator → Interval → Interval → Obligation
  | .add => .add | .subtract => .subtract | .multiply => .multiply
  | .divide => .divide | .modulo => .modulo | .remainder => .remainder

theorem UnaryOperator.obligations_discharge {op : UnaryOperator} {input output : Interval}
    (accepted : op.infer input = some output) : discharged (op.obligations (some input)) = true := by
  cases op <;> simp_all [obligations, infer, discharged, unaryObligation, Obligation.discharge,
    accepted_iff]

theorem BinaryOperator.obligation_discharge {op : BinaryOperator} {left right output : Interval}
    (found : accepted (op.check left right) = some output) :
    (op.obligation left right).discharge = true := by
  have safe := ((accepted_iff _ _).mp found).1
  cases op <;> exact safe

/-- The original operator tree supplies all arithmetic and array-index checks.
Calls keep their own argument checks and their declared result range. A failed
operand leaves an impossible schema, never an empty successful obligation set. -/
def IntegerOperand.obligations (checker : Checker) (calls : CallObligations) (flow : Predicate.Flow) :
    IntegerOperand → List Predicate.Obligation
  | .existing expression => (expression.obligations flow.scalars).map .scalar
  | .call key =>
      if key.kind ≠ .integer then [.impossible] else
      match checker flow key with
      | some (.integer bounds) => calls flow key ++ [.scalar (.range bounds)]
      | _ => [.impossible]
  | .indexed array index => index.obligations checker calls flow ++
      match index.infer checker flow with
      | none => [.impossible]
      | some indices => [.scalar (.arrayIndex array indices),
          .scalar (unaryObligation .range (arrayReadRange flow.scalars array indices))]
  | .unary op value => value.obligations checker calls flow ++
      (op.obligations (value.infer checker flow)).map .scalar
  | .binary op left right => left.obligations checker calls flow ++ right.obligations checker calls flow ++
      [.scalar (binaryObligation op.obligation (left.infer checker flow) (right.infer checker flow))]

theorem IntegerOperand.obligations_discharge {checker : Checker} {calls : CallObligations}
    (nested : calls.Complete checker) (term : IntegerOperand) {flow : Predicate.Flow} {bounds : Interval}
    (inferred : term.infer checker flow = some bounds) :
    Predicate.discharged (term.obligations checker calls flow) = true := by
  induction term generalizing bounds with
  | existing expression => exact (Predicate.scalar_discharged _).trans (expression.obligations_discharge inferred)
  | call key =>
    simp only [infer] at inferred
    split at inferred
    · contradiction
    · rename_i kind
      obtain ⟨domain, found, checked⟩ := Option.bind_eq_some_iff.mp inferred
      cases domain with
      | boolean | array => contradiction
      | integer interval =>
        have safe := ((accepted_iff _ _).mp checked).1
        simp only [obligations, ite_eq_right kind, found, Predicate.discharged_append,
          nested flow key _ found, Bool.true_and]
        simp [Predicate.discharged, Predicate.Obligation.discharge, Obligation.discharge, safe]
  | indexed array index ih =>
    obtain ⟨indices, checkedIndex, read⟩ := Option.bind_eq_some_iff.mp inferred
    simp only [obligations, checkedIndex, Predicate.discharged_append, ih checkedIndex, Bool.true_and]
    simp [read, Predicate.discharged, Predicate.Obligation.discharge, unaryObligation, Obligation.discharge,
      arrayReadRange_index read, arrayReadRange_checked read]
  | unary op value ih =>
    obtain ⟨input, checkedInput, operated⟩ := Option.bind_eq_some_iff.mp inferred
    rw [obligations, Predicate.discharged_append, ih checkedInput, Predicate.scalar_discharged,
      checkedInput, op.obligations_discharge operated]
    rfl
  | binary op left right ihl ihr =>
    obtain ⟨a, first, tail⟩ := Option.bind_eq_some_iff.mp inferred
    obtain ⟨b, second, operated⟩ := Option.bind_eq_some_iff.mp tail
    simp only [obligations, Predicate.discharged_append, ihl first, ihr second, Bool.true_and]
    simp [first, second, binaryObligation, Predicate.discharged, Predicate.Obligation.discharge,
      op.obligation_discharge operated]

theorem IntegerOperand.obligations_valid {checker : Checker} {calls : CallObligations}
    (nested : calls.Complete checker) {term : IntegerOperand} {flow : Predicate.Flow} {bounds : Interval}
    (inferred : term.infer checker flow = some bounds) :
    ∀ obligation ∈ term.obligations checker calls flow, obligation.Valid := by
  have all := List.all_eq_true.mp (term.obligations_discharge nested inferred)
  exact fun obligation member => Predicate.Obligation.discharge_sound (all obligation member)

end Silver.ScalarFunctions.Occurrence
