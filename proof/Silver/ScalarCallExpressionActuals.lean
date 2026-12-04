module

public import Silver.ScalarCallBooleanOperands
public import Silver.ScalarCallOccurrencePackage

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Packages

inductive ExpressionActual
  | integer (term : IntegerOperand)
  | boolean (term : BooleanOperand)
  | array (typeId : Nat) (source : Integer.ArrayDescriptor)

def ExpressionActual.Readable (caller : Caller) : ExpressionActual → Prop
  | .boolean term => term.Readable caller
  | .integer _ | .array _ _ => True

def ExpressionActual.calls : ExpressionActual → List Key
  | .integer term => term.calls
  | .boolean term => term.calls
  | .array _ _ => []

def ExpressionActual.check (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    (formal : ScalarType) : ExpressionActual → Bool
  | .integer term => match formal with
    | .integer target => (term.infer checker flow).any fun bounds => !bounds.isEmpty && bounds.included target
    | _ => false
  | .boolean term => match formal with
    | .boolean => (term.analyze caller checker flow).isSome
    | _ => false
  | .array typeId source =>
    (Actual.array typeId source).check caller.shape caller.analysis flow caller.booleans formal

def ExpressionActual.evaluate (evaluator : Evaluator) (state : State) : ExpressionActual → Option Value
  | .integer term => (term.evaluate evaluator state).map Value.integer
  | .boolean term => (term.evaluate evaluator state).map Value.boolean
  | .array typeId source => (Actual.array typeId source).checkedEvaluate state

def expressionActualOps (caller : Caller) : Operations ExpressionActual where
  check := ExpressionActual.check caller
  evaluate := ExpressionActual.evaluate

theorem expressionActualOps_sound (caller : Caller) :
    (expressionActualOps caller).Sound caller.Allows (ExpressionActual.Readable caller) := by
  intro checker evaluator nested flow formal actual readable checked state allowed
  cases actual with
  | integer term =>
    cases formal with
    | boolean | array => contradiction
    | integer target =>
      cases inferred : term.infer checker flow with
      | none => simp [expressionActualOps, ExpressionActual.check, inferred] at checked
      | some bounds =>
        have included : bounds.included target = true :=
          (Bool.and_eq_true_iff.mp (by
            simpa only [expressionActualOps, ExpressionActual.check, inferred, Option.any_some] using checked)).2
        obtain ⟨v, evaluated, inside⟩ := term.sound nested allowed inferred
        exact ⟨.integer v, by simp [expressionActualOps, ExpressionActual.evaluate, evaluated],
          Integer.Interval.included_sound included inside⟩
  | boolean term =>
    cases formal with
    | integer | array => contradiction
    | boolean =>
      obtain ⟨flows, analyzed⟩ := Option.isSome_iff_exists.mp checked
      obtain ⟨v, evaluated, _⟩ := term.sound nested readable allowed analyzed
      exact ⟨.boolean v, by simp [expressionActualOps, ExpressionActual.evaluate, evaluated], trivial⟩
  | array typeId source =>
    obtain ⟨rejected, permission⟩ := allowed.2.2
    have safe := (Actual.array typeId source).check_sound allowed.2.1 (hasArguments := caller.hasArguments)
      trivial permission checked
    exact ⟨_, (Actual.array typeId source).checkedEvaluate_agrees allowed.2.1 safe.1, safe.2⟩

def ExpressionActual.ofExisting : Actual → ExpressionActual
  | .integer expr => .integer (.existing expr)
  | .boolean cond => .boolean (.existing cond)
  | .array typeId source => .array typeId source

theorem ExpressionActual.ofExisting_agrees (actual : Actual) (caller : Caller)
    (checker : Checker) (evaluator : Evaluator) (flow : Predicate.Flow) (formal : ScalarType) (state : State) :
    (ofExisting actual).check caller checker flow formal = actual.check caller.shape caller.analysis flow caller.booleans formal ∧
      (ofExisting actual).evaluate evaluator state = actual.checkedEvaluate state := by
  cases actual with
  | integer expr =>
    cases formal <;> simp only [ofExisting, check, evaluate, IntegerOperand.infer, IntegerOperand.evaluate,
      Actual.check, Actual.checkedEvaluate, and_self]
    cases expr.infer flow.scalars <;> exact ⟨rfl, trivial⟩
  | boolean cond =>
    cases formal <;> simp only [ofExisting, check, evaluate, BooleanOperand.analyze, BooleanOperand.evaluate,
      Actual.check, Actual.checkedEvaluate, and_self]
    cases cond.checkBounds caller.shape caller.analysis flow caller.booleans <;> exact ⟨rfl, trivial⟩
  | array => exact ⟨rfl, rfl⟩

/-- Each actual of a reached local or package function is checked in the same
caller state. Nested scalar expressions compute their own checked values
under the strictly contained occurrence and the reached Boolean flow. -/
theorem checked_expression_actuals (caller : Caller) {localDefinitions : List Definition}
    {packages : List PhasedRoutineEntry} {schema : StateSchema} {library : RoutineLibrary}
    {entries : List (Entry ExpressionActual)} (globals : State → Frame)
    (localChecked : DefinitionsChecked [] localDefinitions) (valid : schema.Valid)
    (forms : ∀ entry ∈ packages, entry.Form schema) (packageChecked : checkPhasedLibrary schema packages = some library)
    (privateFits : ∀ state, caller.stateInvariant state → schema.Fits (globals state))
    (originals : ∀ entry ∈ entries, ∀ arg ∈ entry.written, arg.2.value.Readable caller) :
    let bodies := bodiesOf localDefinitions (packageFrom globals .empty 1 packages)
    Agrees caller.Allows (checkAt (expressionActualOps caller) entries bodies)
      (evaluateAt (expressionActualOps caller) entries bodies) :=
  checked_execution (expressionActualOps_sound caller) originals
    (program_bodies_sound caller globals localChecked valid forms packageChecked privateFits)

end Silver.ScalarFunctions.Occurrence
