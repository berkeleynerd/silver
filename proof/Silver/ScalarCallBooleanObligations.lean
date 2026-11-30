module

public import Silver.ScalarCallTextObligations
public import Silver.ScalarCallBooleanOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

/-- Syntactic operands retain their checks even when the branch is empty.
Short-circuit right operands use the left result's reached flow; eager
operators check both operands in the unchanged incoming flow. -/
def BooleanOperand.obligations (caller : Caller) (checker : Checker) (calls : CallObligations)
    (flow : Predicate.Flow) : BooleanOperand → List Predicate.Obligation
  | .existing condition => condition.obligations caller.shape caller.analysis flow caller.booleans
  | .call key => if key.kind = .boolean ∧ checker flow key = some .boolean then calls flow key else [.impossible]
  | .scalarCompare _ left right => left.obligations checker calls flow ++ right.obligations checker calls flow
  | .textCompare relation => relation.obligations caller checker calls flow
  | .indexed array index => index.obligations checker calls flow ++
      (if array.initialized caller.booleans then [] else [.impossible]) ++
      match index.infer checker flow with
      | some bounds => [.scalar (.arrayIndex array.layout bounds)]
      | none => [.impossible]
  | .grouped inner | .negated inner => inner.obligations caller checker calls flow
  | .shortCircuit reachesOn left right => left.obligations caller checker calls flow ++
      match left.analyze caller checker flow with
      | some branches => right.obligations caller checker calls (branches reachesOn)
      | none => [.impossible]
  | .eager _ left right => left.obligations caller checker calls flow ++ right.obligations caller checker calls flow

theorem BooleanOperand.obligations_discharge {caller : Caller} {checker : Checker} {calls : CallObligations}
    (nested : calls.Complete checker) (term : BooleanOperand) {flow : Predicate.Flow} {flows : OutcomeFlows}
    (analyzed : term.analyze caller checker flow = some flows) :
    Predicate.discharged (term.obligations caller checker calls flow) = true := by
  induction term generalizing flow flows with
  | existing condition =>
    simp only [analyze] at analyzed
    split at analyzed
    · rename_i checked
      exact (condition.obligations_exact caller.shape caller.analysis flow caller.booleans).trans checked
    · contradiction
  | call key =>
    simp only [analyze] at analyzed
    split at analyzed
    · rename_i checked
      rw [obligations, ite_eq_left checked]
      exact nested flow key .boolean checked.2
    · contradiction
  | scalarCompare op left right =>
    simp only [analyze] at analyzed
    split at analyzed
    · rename_i checked
      obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨a, lhs⟩ := Option.isSome_iff_exists.mp first
      obtain ⟨b, rhs⟩ := Option.isSome_iff_exists.mp second
      rw [obligations, Predicate.discharged_append, left.obligations_discharge nested lhs,
        right.obligations_discharge nested rhs]
      rfl
    · contradiction
  | textCompare relation => exact relation.obligations_discharge nested analyzed
  | indexed array index =>
    obtain ⟨bounds, inferred, selected⟩ := Option.bind_eq_some_iff.mp analyzed
    split at selected
    · rename_i checked
      obtain ⟨initialized, safe⟩ := Bool.and_eq_true_iff.mp checked
      simp only [obligations, Predicate.discharged_append, index.obligations_discharge nested inferred,
        initialized, ↓reduceIte, inferred, Bool.true_and]
      simp [Predicate.discharged, Predicate.Obligation.discharge, Integer.Obligation.discharge, safe]
    · contradiction
  | grouped _ ih => exact ih analyzed
  | negated _ ih =>
    obtain ⟨branches, found, _⟩ := Option.map_eq_some_iff.mp analyzed
    exact ih found
  | shortCircuit reachesOn left right ihl ihr =>
    obtain ⟨branches, first, tail⟩ := Option.bind_eq_some_iff.mp analyzed
    obtain ⟨after, second, _⟩ := Option.map_eq_some_iff.mp tail
    rw [obligations, Predicate.discharged_append, ihl first, first, ihr second]
    rfl
  | eager op left right ihl ihr =>
    obtain ⟨branches, first, tail⟩ := Option.bind_eq_some_iff.mp analyzed
    obtain ⟨after, second, _⟩ := Option.map_eq_some_iff.mp tail
    rw [obligations, Predicate.discharged_append, ihl first, ihr second]
    rfl

end Silver.ScalarFunctions.Occurrence
