module

public import Silver.ScalarCallBooleanObligations
public import Silver.ScalarCallOccurrenceObligations
public import Silver.ScalarCallExpressionActuals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

/-- Every scalar actual contributes its evaluation checks followed by the
formal-subtype conversion. Existing named-array actuals retain their length
schema and their existing nominal/domain admission checks. -/
def ExpressionActual.obligations (caller : Caller) : ActualObligations ExpressionActual :=
  fun checker calls flow formal actual => match formal, actual with
  | .integer target, .integer term => term.obligations checker calls flow ++
      match term.infer checker flow with
      | some bounds => [.scalar (.within bounds target)]
      | none => [.impossible]
  | .boolean, .boolean term => term.obligations caller checker calls flow
  | _, .array typeId source => Predicate.actualObligations caller.shape caller.analysis flow caller.booleans formal (.array typeId source)
  | _, _ => [.impossible]

theorem expressionActualObligations_complete (caller : Caller) :
    (ExpressionActual.obligations caller).Complete (expressionActualOps caller) := by
  intro checker calls nested flow formal actual checked
  cases actual with
  | integer term =>
    cases formal with
    | boolean | array => contradiction
    | integer target =>
      cases found : term.infer checker flow with
      | none => simp [expressionActualOps, ExpressionActual.check, found] at checked
      | some bounds =>
        have included : bounds.included target = true :=
          (Bool.and_eq_true_iff.mp (show (!bounds.isEmpty && bounds.included target) = true from by
            simpa only [expressionActualOps, ExpressionActual.check, found, Option.any_some] using checked)).2
        simp only [ExpressionActual.obligations, Predicate.discharged_append,
          term.obligations_discharge nested found, Bool.true_and, found]
        simpa [Predicate.discharged, Predicate.Obligation.discharge, Integer.Obligation.discharge] using included
  | boolean term =>
    cases formal with
    | integer | array => contradiction
    | boolean =>
      obtain ⟨flows, analyzed⟩ := Option.isSome_iff_exists.mp checked
      exact term.obligations_discharge nested analyzed
  | array typeId source =>
    change (Actual.array typeId source).check caller.shape caller.analysis flow caller.booleans formal = true at checked
    have done := Predicate.actual_obligations_discharge checked
    cases formal <;> exact done

/-- The old whole-call schemas are literally retained for original actuals;
the new recursion only adds the schemas of newly admitted nested operands. -/
theorem ExpressionActual.ofExisting_obligations (actual : Actual) (caller : Caller)
    (checker : Checker) (calls : CallObligations) (flow : Predicate.Flow) (formal : ScalarType) :
    (ofExisting actual).obligations caller checker calls flow formal =
      Predicate.actualObligations caller.shape caller.analysis flow caller.booleans formal actual := by
  cases actual <;> cases formal <;> rfl

theorem original_inputs_obligations (caller : Caller) (checker : Actual → Checker)
    (calls : Actual → CallObligations) (flow : Predicate.Flow) (formals : List ScalarType) (actuals : List Actual) :
    inputObligations (fun formal actual => (ExpressionActual.ofExisting actual).obligations caller
      (checker actual) (calls actual) flow formal) formals actuals =
      Predicate.actualsObligations caller.shape caller.analysis flow caller.booleans formals actuals := by
  induction formals generalizing actuals with
  | nil => cases actuals <;> rfl
  | cons formal formals ih =>
    cases actuals with
    | nil => rfl
    | cons actual actuals =>
      rw [inputObligations, Predicate.actualsObligations, ExpressionActual.ofExisting_obligations, ih]

def expressionCallObligations (caller : Caller) (entries : List (Entry ExpressionActual)) (bodies : Bodies) : CallObligations :=
  callObligationsAt (expressionActualOps caller) (ExpressionActual.obligations caller) entries bodies

theorem expressionCallObligations_complete (caller : Caller) (entries : List (Entry ExpressionActual)) (bodies : Bodies) :
    (expressionCallObligations caller entries bodies).Complete (checkAt (expressionActualOps caller) entries bodies) :=
  call_obligationsAt_complete (expressionActualObligations_complete caller) entries bodies

/-- This closes the recursive collector: the caller supplies the original
occurrence table and successful admission, not a premise asserting that its
nested checks are already proved. -/
theorem integer_expression_obligations {caller : Caller} {entries : List (Entry ExpressionActual)} {bodies : Bodies}
    {flow : Predicate.Flow} {term : IntegerOperand} {bounds : Integer.Interval}
    (checked : term.infer (checkAt (expressionActualOps caller) entries bodies) flow = some bounds) :
    Predicate.discharged (term.obligations (checkAt (expressionActualOps caller) entries bodies)
      (expressionCallObligations caller entries bodies) flow) = true :=
  term.obligations_discharge (expressionCallObligations_complete caller entries bodies) checked

theorem boolean_expression_obligations {caller : Caller} {entries : List (Entry ExpressionActual)} {bodies : Bodies}
    {flow : Predicate.Flow} {term : BooleanOperand} {flows : OutcomeFlows}
    (checked : term.analyze caller (checkAt (expressionActualOps caller) entries bodies) flow = some flows) :
    Predicate.discharged (term.obligations caller (checkAt (expressionActualOps caller) entries bodies)
      (expressionCallObligations caller entries bodies) flow) = true :=
  term.obligations_discharge (expressionCallObligations_complete caller entries bodies) checked

end Silver.ScalarFunctions.Occurrence
