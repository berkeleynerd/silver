module

public import Silver.ScalarCallExpressionObligations
public import Silver.ScalarInitializerSourceFrameEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Integer

private theorem dischargedLength {length : Compose.LengthSummary}
    (cap : length.upper.length maxSourceLength ≤ maxSourceLength) :
    (Predicate.Obligation.stringRange (PathFacts.Context.initial maxSourceLength) length).discharge = true := by
  have fixed : length.staticLength ≤ maxSourceLength :=
    Nat.le_trans (Nat.le_add_right length.staticLength _) cap
  have zero : length.upper.length 0 ≤ maxSourceLength := by simpa [Bindings.Summary.length, Compose.LengthSummary.upper] using fixed
  simp [Predicate.Obligation.discharge, Predicate.fitsLengthSummary, Predicate.fitsSummary, PathFacts.Context.initial, fixed, cap, zero]

/-- Every binary concatenate creates an Ada String object. Its byte length is
bounded over the full input domain. When the left operand can be nonnull, its
last index extended by the right operand's length must fit the Integer base
range. A known-null left operand retains the right operand's original bounds. -/
def TextEstimate.concatenationChecks (left right : TextEstimate) : List Predicate.Obligation :=
  let length := left.length.add right.length
  let high := left.last.upper + right.length.upper.length maxSourceLength
  [.stringRange (PathFacts.Context.initial maxSourceLength) length] ++
    if left.length.upper.length maxSourceLength = 0 then []
    else [.scalar (.within ⟨minValue, high⟩ .full)]

theorem TextEstimate.concatenationChecks_discharge {a b c : TextEstimate}
    (checked : a.concatenate b = some c) : Predicate.discharged (a.concatenationChecks b) = true := by
  by_cases tooLong : (a.length.add b.length).upper.length maxSourceLength > maxSourceLength
  · simp only [TextEstimate.concatenate, tooLong, ↓reduceIte, reduceCtorEq] at checked
  have length := dischargedLength (Nat.le_of_not_gt tooLong)
  rw [concatenationChecks, Predicate.discharged_append]
  change (_ && true && _) = true
  rw [length]
  simp only [Bool.true_and]
  by_cases emptyLeft : a.length.upper.length maxSourceLength = 0
  · simp [emptyLeft, Predicate.discharged]
  · by_cases tooHigh : a.last.upper + (b.length.upper.length maxSourceLength : Int) > maxValue
    · simp only [TextEstimate.concatenate, tooLong, emptyLeft, tooHigh, ↓reduceIte, reduceCtorEq] at checked
    · simp [emptyLeft, Predicate.discharged, Predicate.Obligation.discharge, Integer.Obligation.discharge,
        Interval.included, Interval.full, Int.le_of_not_gt tooHigh]

def TextTerm.initializerChecks (names : TextNames) (caller : Caller) (checker : Checker) (calls : CallObligations)
    (flow : Predicate.Flow) : TextTerm → List Predicate.Obligation
  | .concatenate left right =>
      left.initializerChecks names caller checker calls flow ++ right.initializerChecks names caller checker calls flow ++
        match left.check names caller checker flow, right.check names caller checker flow with
        | some a, some b => a.concatenationChecks b
        | _, _ => [.impossible]
  | .image operand => (ExpressionActual.integer operand).obligations caller checker calls flow (.integer .full)
  | atom => atom.lengthObligations names checker calls flow

theorem captureInteger_actual {caller : Caller} {checker flow domain term b}
    (captured : captureInteger checker flow domain term = some b) :
    (ExpressionActual.integer term).check caller checker flow (.integer domain) = true := by
  obtain ⟨v, parsed, accepted⟩ := Option.bind_eq_some_iff.mp captured
  split at accepted
  · rename_i bounds
    simpa only [ExpressionActual.check, parsed, Option.any_some] using bounds
  · contradiction

theorem TextTerm.initializerChecks_discharge {names caller checker calls flow}
    (complete : CallObligations.Complete calls checker) (term : TextTerm) {estimate : TextEstimate}
    (checked : term.check names caller checker flow = some estimate) :
    Predicate.discharged (term.initializerChecks names caller checker calls flow) = true := by
  induction term generalizing estimate with
  | literal | reference | argument => rfl
  | image operand =>
    obtain ⟨b, captured, _⟩ := Option.bind_eq_some_iff.mp checked
    exact expressionActualObligations_complete caller checker calls complete flow (.integer .full) (.integer operand)
      (captureInteger_actual (caller := caller) captured)
  | slice target lower upper =>
    apply (TextTerm.slice target lower upper).lengthObligations_discharge complete
    exact Option.map_eq_some_iff.mpr ⟨estimate, checked, rfl⟩
  | characterAt target index =>
    apply (TextTerm.characterAt target index).lengthObligations_discharge complete
    exact Option.map_eq_some_iff.mpr ⟨estimate, checked, rfl⟩
  | concatenate left right ihl ihr =>
    obtain ⟨a, first, next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨b, second, concat⟩ := Option.bind_eq_some_iff.mp next
    simp only [initializerChecks, first, second, Predicate.discharged_append, ihl first, ihr second,
      TextEstimate.concatenationChecks_discharge concat, Bool.true_and]

def TextEstimate.targetChecks (estimate : TextEstimate) (flow : Predicate.Flow) (domain : TextDomain) :
    List Predicate.Obligation :=
  [.intervalLength flow.path estimate.length domain.lengthBound.summary] ++
    match domain with
    | .argument => []
    | .fixed b => [.scalar (.within estimate.first (.singleton b.first)), .scalar (.within estimate.last (.singleton b.last))]

private theorem sameSummary (path : PathFacts.Context) (s : Bindings.Summary) : Predicate.equalSummary path s s = true := by
  cases regions : path.validLengths <;> simp [Predicate.equalSummary, regions]

private theorem exactLength {length : Compose.LengthSummary} {s : Bindings.Summary} (path : PathFacts.Context)
    (known : length.exact = some s) : Predicate.equalLengthSummary path length s = true := by
  unfold Compose.LengthSummary.exact at known
  split at known
  · rename_i good
    obtain ⟨nonempty, same⟩ := Bool.and_eq_true_iff.mp good
    cases known
    have ordinary : length.empty = false := by simpa only [Bool.not_eq_true'] using nonempty
    have lo : length.lower = length.upper := by
      simp [Compose.LengthSummary.lower, Compose.LengthSummary.upper, of_decide_eq_true same]
    simp [Predicate.equalLengthSummary, ordinary, lo, sameSummary]
  · contradiction

theorem TextEstimate.targetChecks_discharge {estimate : TextEstimate} {flow : Predicate.Flow} {domain : TextDomain}
    (fits : estimate.accepts domain = true) : Predicate.discharged (estimate.targetChecks flow domain) = true := by
  obtain ⟨eq, geometry⟩ := Bool.and_eq_true_iff.mp fits
  have length := exactLength flow.path (of_decide_eq_true eq)
  cases domain with
  | argument => simpa [targetChecks, Predicate.discharged, Predicate.Obligation.discharge] using length
  | fixed b =>
    obtain ⟨first, last⟩ := of_decide_eq_true geometry
    simp [targetChecks, Predicate.discharged, Predicate.Obligation.discharge, Integer.Obligation.discharge,
      first, last, Interval.included, Interval.singleton, length]

end Silver.ScalarFunctions.Initializers
