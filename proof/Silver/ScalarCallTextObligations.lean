module

public import Silver.ScalarCallIntegerObligations
public import Silver.ScalarCallTextComparisons

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer

theorem captureInteger_inferred {checker flow declared term bounds}
    (captured : captureInteger checker flow declared term = some bounds) :
    term.infer checker flow = some bounds ∧ bounds.included declared = true := by
  obtain ⟨interval, inferred, captured⟩ := Option.bind_eq_some_iff.mp captured
  split at captured
  · rename_i accepted
    cases captured
    exact ⟨inferred, (Bool.and_eq_true_iff.mp accepted).2⟩
  · contradiction

/-- Index and slice operands retain their calls and bounds. Concatenation in
the executable length reader combines bytes; the containing output or
comparison adds the complete reached-path length check. -/
def TextTerm.lengthObligations (names : TextNames) (checker : Checker) (calls : CallObligations)
    (flow : Predicate.Flow) : TextTerm → List Predicate.Obligation
  | .literal _ | .reference _ | .argument => []
  | .image term => term.obligations checker calls flow
  | .slice target lower upper => lower.obligations checker calls flow ++ upper.obligations checker calls flow ++
      match names.fixed target, lower.infer checker flow, upper.infer checker flow with
      | some base, some a, some b => [.scalar (.stringSlice base.first base.length a b)]
      | _, _, _ => [.impossible]
  | .characterAt target index => index.obligations checker calls flow ++
      match names.fixed target, index.infer checker flow with
      | some base, some indices => [.scalar (.stringIndex base.first base.length indices)]
      | _, _ => [.impossible]
  | .concatenate left right => left.lengthObligations names checker calls flow ++
      right.lengthObligations names checker calls flow

theorem TextTerm.lengthObligations_discharge {names : TextNames} {caller : Caller} {checker : Checker}
    {calls : CallObligations} (nested : calls.Complete checker) (term : TextTerm)
    {flow : Predicate.Flow} {length : Compose.LengthSummary}
    (inferred : term.inferLength names caller checker flow = some length) :
    Predicate.discharged (term.lengthObligations names checker calls flow) = true := by
  induction term generalizing length with
  | literal | reference | argument => rfl
  | image term =>
    obtain ⟨bounds, found, _⟩ := Option.map_eq_some_iff.mp inferred
    exact term.obligations_discharge nested found
  | slice target lower upper =>
    obtain ⟨estimate, checked, _⟩ := Option.map_eq_some_iff.mp inferred
    obtain ⟨base, named, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨a, lowerRead, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨b, upperRead, selected⟩ := Option.bind_eq_some_iff.mp tail
    split at selected
    · rename_i safe
      have lo := (captureInteger_inferred lowerRead).1
      have hi := (captureInteger_inferred upperRead).1
      simp only [lengthObligations, Predicate.discharged_append, lower.obligations_discharge nested lo,
        upper.obligations_discharge nested hi, Bool.true_and, named, lo, hi]
      simpa [Predicate.discharged, Predicate.Obligation.discharge, Obligation.discharge] using safe
    · contradiction
  | characterAt target index =>
    obtain ⟨estimate, checked, _⟩ := Option.map_eq_some_iff.mp inferred
    obtain ⟨base, named, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨indices, indexRead, selected⟩ := Option.bind_eq_some_iff.mp tail
    split at selected
    · rename_i safe
      have read := (captureInteger_inferred indexRead).1
      simp only [lengthObligations, Predicate.discharged_append, index.obligations_discharge nested read,
        Bool.true_and, named, read]
      simpa [Predicate.discharged, Predicate.Obligation.discharge, Obligation.discharge] using safe
    · contradiction
  | concatenate left right ihl ihr =>
    obtain ⟨a, first, tail⟩ := Option.bind_eq_some_iff.mp inferred
    obtain ⟨b, second, _⟩ := Option.bind_eq_some_iff.mp tail
    rw [lengthObligations, Predicate.discharged_append, ihl first, ihr second]
    rfl

end Silver.ScalarFunctions.Initializers

namespace Silver.ScalarFunctions.Occurrence

def TextRelation.obligations (relation : TextRelation) (caller : Caller) (checker : Checker)
    (calls : CallObligations) (flow : Predicate.Flow) : List Predicate.Obligation :=
  relation.left.lengthObligations relation.names checker calls flow ++
    relation.right.lengthObligations relation.names checker calls flow ++
      match relation.left.inferLength relation.names caller checker flow,
          relation.right.inferLength relation.names caller checker flow with
      | some a, some b => match relation.op with
        | .string _ => [.stringRange flow.path a, .stringRange flow.path b]
        | .character _ => []
      | _, _ => [.impossible]

theorem TextRelation.obligations_discharge {caller : Caller} {checker : Checker} {calls : CallObligations}
    (nested : calls.Complete checker) (relation : TextRelation) {flow flows}
    (analyzed : relation.analyze caller checker flow = some flows) :
    Predicate.discharged (relation.obligations caller checker calls flow) = true := by
  obtain ⟨a, first, tail⟩ := Option.bind_eq_some_iff.mp analyzed
  obtain ⟨b, second, selected⟩ := Option.bind_eq_some_iff.mp tail
  split at selected
  · rename_i safe
    have fits := (Bool.and_eq_true_iff.mp safe).2
    simp only [obligations, Predicate.discharged_append, relation.left.lengthObligations_discharge nested first,
      relation.right.lengthObligations_discharge nested second, Bool.true_and, first, second]
    cases op : relation.op with
    | string unequal =>
      simpa [op, TextOperator.accepts, Predicate.discharged, Predicate.Obligation.discharge] using fits
    | character => rfl
  · contradiction

end Silver.ScalarFunctions.Occurrence
