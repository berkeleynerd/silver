module

public import Silver.ScalarCallIntegerObligations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

abbrev ActualObligations (α : Type) :=
  Checker → CallObligations → Predicate.Flow → ScalarType → α → List Predicate.Obligation

def ActualObligations.Complete (schemas : ActualObligations α) (ops : Operations α) : Prop :=
  ∀ checker calls, calls.Complete checker → ∀ flow formal actual,
    ops.check checker flow formal actual = true →
      Predicate.discharged (schemas checker calls flow formal actual) = true

/-- Use precisely the nesting test of the actual checker. An out-of-span
reference contributes an impossible check rather than another occurrence. -/
def withinActualObligations (outer : Key) (actual : Payload α) (calls : CallObligations) : CallObligations :=
  fun flow child =>
    if child.site.Nested outer.site ∧ actual.span.first ≤ child.site.span.first ∧
        child.site.span.after ≤ actual.span.after then calls flow child else [.impossible]

theorem CallObligations.Complete.within {calls : CallObligations} {checker : Checker}
    (complete : calls.Complete checker) (outer : Key) (actual : Payload α) :
    (withinActualObligations outer actual calls).Complete (withinActual outer actual checker) := by
  intro flow child domain checked
  unfold withinActual at checked
  unfold withinActualObligations
  split at checked
  · rename_i inside
    rw [ite_eq_left inside]
    exact complete flow child domain checked
  · contradiction

def inputObligations (schemas : ScalarType → α → List Predicate.Obligation) :
    List ScalarType → List α → List Predicate.Obligation
  | [], [] => []
  | formal :: formals, actual :: actuals => schemas formal actual ++ inputObligations schemas formals actuals
  | _, _ => [.impossible]

theorem input_obligations_discharge {check : ScalarType → α → Bool}
    {schemas : ScalarType → α → List Predicate.Obligation} {formals : List ScalarType} {actuals : List α}
    (complete : ∀ formal actual, check formal actual = true → Predicate.discharged (schemas formal actual) = true)
    (checked : checkInputs check formals actuals = true) :
    Predicate.discharged (inputObligations schemas formals actuals) = true := by
  induction formals generalizing actuals with
  | nil => cases actuals <;> first | rfl | contradiction
  | cons formal formals ih =>
    cases actuals with
    | nil => contradiction
    | cons actual actuals =>
      obtain ⟨first, rest⟩ := Bool.and_eq_true_iff.mp checked
      rw [inputObligations, Predicate.discharged_append, complete formal actual first, ih rest]
      rfl

/-- Resolve the original occurrence and its named/positional formal order.
Every actual keeps the same reached incoming flow and its own containment
boundary. Earlier callable bodies supply declarations; no result oracle is
substituted for the checks inside an actual expression. -/
def callObligations (ops : Operations α) (schemas : ActualObligations α)
    (entries : List (Entry α)) (bodies : Bodies) : Nat → CallObligations
  | 0, _, _ => [.impossible]
  | fuel + 1, flow, key =>
    match resolve entries bodies key with
    | none => [.impossible]
    | some resolved => inputObligations
        (fun formal arg => schemas (withinActual key arg.2 (check ops entries bodies fuel))
          (withinActualObligations key arg.2 (callObligations ops schemas entries bodies fuel))
          flow formal arg.2.value)
        resolved.body.signature.formals resolved.arguments

theorem call_obligations_complete {ops : Operations α} {schemas : ActualObligations α}
    (complete : schemas.Complete ops) (entries : List (Entry α)) (bodies : Bodies) (fuel : Nat) :
    (callObligations ops schemas entries bodies fuel).Complete (check ops entries bodies fuel) := by
  induction fuel with
  | zero => intro flow key domain impossible; contradiction
  | succ fuel ih =>
    intro flow key domain checked
    obtain ⟨resolved, found, last⟩ := Option.bind_eq_some_iff.mp checked
    split at last
    · rename_i accepted
      rw [callObligations, found]
      exact input_obligations_discharge
        (fun formal arg known => complete _ _ (ih.within key arg.2) flow formal arg.2.value known) accepted
    · contradiction

def callObligationsAt (ops : Operations α) (schemas : ActualObligations α)
    (entries : List (Entry α)) (bodies : Bodies) : CallObligations :=
  fun flow key => callObligations ops schemas entries bodies (key.site.width + 1) flow key

theorem call_obligationsAt_complete {ops : Operations α} {schemas : ActualObligations α}
    (complete : schemas.Complete ops) (entries : List (Entry α)) (bodies : Bodies) :
    (callObligationsAt ops schemas entries bodies).Complete (checkAt ops entries bodies) :=
  fun flow key => call_obligations_complete complete entries bodies (key.site.width + 1) flow key

end Silver.ScalarFunctions.Occurrence
