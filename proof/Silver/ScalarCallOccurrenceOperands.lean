module

public import Silver.ScalarCallOccurrenceFuel

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence

structure Caller where
  hasArguments : Bool
  shape : Bindings.Shape
  analysis : Integer.Analysis
  booleans : Boolean.Analysis
  /-- The program state at this call supplies the private package objects. -/
  stateInvariant : State → Prop := fun _ => True
  /-- Permission to query the validity of the invocation's argument world.
  A procedure may have this permission without owning a dynamic String. -/
  validityAllowed : Bool := hasArguments

def Caller.Allows (caller : Caller) (flow : Predicate.Flow) (state : State) : Prop :=
  caller.stateInvariant state ∧ Bindings.Fits caller.shape state.input state.values ∧
    ∃ rejected, flow.Allows state.inputValid state.input.length rejected state.integers

def fitsFormal : ScalarType → ScalarType → Bool
  | .integer result, .integer formal => !result.isEmpty && result.included formal
  | .boolean, .boolean => true
  | _, _ => false

theorem fitsFormal_sound {result formal : ScalarType} {value : Value}
    (accepted : fitsFormal result formal = true) (returned : result.Contains value) :
    formal.Contains value := by
  cases result <;> cases formal <;> cases value <;> simp_all only [fitsFormal, ScalarType.Contains,
    Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true]
  exact Integer.Interval.included_sound accepted.2 returned

/-- A full call-free actual retains the existing semantic tree. A nested call
uses the checked value of the occurrence at its original site. -/
inductive Operand
  | existing (actual : Actual)
  | call (key : Key)

def Operand.Readable (caller : Caller) : Operand → Prop
  | .existing actual => actual.Readable caller.validityAllowed caller.shape caller.booleans
  | .call _ => True

def operandOps (caller : Caller) : Operations Operand where
  check := fun checker flow formal =>
    fun
    | .existing actual => actual.check caller.shape caller.analysis flow caller.booleans formal
    | .call key => match checker flow key with
      | some result => fitsFormal result formal
      | none => false
  evaluate := fun evaluator state =>
    fun
    | .existing actual => actual.checkedEvaluate state
    | .call key => evaluator state key

theorem operandOps_sound (caller : Caller) :
    (operandOps caller).Sound caller.Allows (Operand.Readable caller) := by
  intro checker evaluator nested flow formal operand readable accepted state allowed
  cases operand with
  | existing actual =>
    obtain ⟨_, strings, rejected, fits⟩ := allowed
    have safe := actual.check_sound strings readable fits accepted
    exact ⟨actual.evaluate state, actual.checkedEvaluate_agrees strings safe.1, safe.2⟩
  | call key =>
    change (match checker flow key with | some result => fitsFormal result formal | none => false) = true at accepted
    cases checked : checker flow key with
    | none => simp [checked] at accepted
    | some result =>
      obtain ⟨value, evaluated, returned⟩ := nested flow key result checked state allowed
      exact ⟨value, evaluated, fitsFormal_sound (by simpa [checked] using accepted) returned⟩

end Silver.ScalarFunctions.Occurrence
