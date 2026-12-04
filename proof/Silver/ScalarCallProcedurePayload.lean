module

public import Silver.ScalarCallNativeInputMeaning
public import Silver.PackageSharedCallSafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
open Predicate Packages

/-- The source association traversal preserves an expression's original span,
or the same writable object used for both copy-in and copyback of `in out`.
Inputs are assembled in formal order before any output write. -/
inductive Argument
  | expression (first : Nat) (input : ParsedInput ReadExpression)
  | inputOutput (target : Target)

def Argument.check (caller : Caller) (bodies : Bodies) (flow : Flow)
    (domain : ScalarType) : Argument → Bool
  | .expression _ input => input.value.term.check caller
      (checkAt (expressionActualOps caller) input.value.nested bodies) flow domain
  | .inputOutput target => (ScalarProcedures.targetRead target).check
      caller.shape caller.analysis flow caller.booleans domain

def Argument.evaluate (caller : Caller) (bodies : Bodies) (state : State) : Argument → Option ScalarFunctions.Value
  | .expression _ input => input.value.term.evaluate
      (evaluateAt (expressionActualOps caller) input.value.nested bodies) state
  | .inputOutput target => (ScalarProcedures.targetRead target).checkedEvaluate state

def Argument.obligations (caller : Caller) (bodies : Bodies) (flow : Flow)
    (domain : ScalarType) : Argument → List Obligation
  | .expression _ input => NativeInput.obligations input caller bodies flow domain
  | .inputOutput target => actualObligations caller.shape caller.analysis flow caller.booleans domain
      (ScalarProcedures.targetRead target)

theorem Argument.discharged {caller bodies flow domain arg}
    (checked : Argument.check caller bodies flow domain arg = true) :
    discharged (Argument.obligations caller bodies flow domain arg) = true := by
  cases arg with
  | expression => exact (NativeInput.checked_schemas checked).1
  | inputOutput => exact actual_obligations_discharge checked

def Argument.Facts (file : OriginalFile) (caller : Caller) : Argument → Prop
  | .expression first input => PayloadFacts file caller first input
  | .inputOutput target => (ScalarProcedures.targetRead target).Readable caller.hasArguments caller.shape caller.booleans

theorem Argument.evaluated {file caller arg domain static reached flow state}
    (original : Argument.Facts file caller arg)
    (checked : Argument.check caller static flow domain arg = true)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    (allowed : caller.Allows flow state) :
    ∃ value, Argument.evaluate caller reached state arg = some value ∧ domain.Contains value := by
  cases arg with
  | expression => exact NativeInput.checked_execution original checked same safe allowed
  | inputOutput target =>
    obtain ⟨_, strings, rejected, incoming⟩ := allowed
    have result := (ScalarProcedures.targetRead target).check_sound strings original incoming checked
    exact ⟨_, Actual.checkedEvaluate_agrees strings result.1, result.2⟩

def argumentObligations (caller : Caller) (bodies : Bodies) (flow : Flow) :
    List ScalarType → List Argument → List Obligation
  | [], [] => []
  | domain :: domains, arg :: args =>
    Argument.obligations caller bodies flow domain arg ++ argumentObligations caller bodies flow domains args
  | _, _ => [.impossible]

theorem argumentObligations_discharged {caller bodies flow domains args}
    (checked : checkInputs (Argument.check caller bodies flow) domains args = true) :
    discharged (argumentObligations caller bodies flow domains args) = true := by
  induction domains generalizing args with
  | nil => cases args <;> simp_all [checkInputs, argumentObligations, discharged]
  | cons domain domains ih =>
    cases args with
    | nil => contradiction
    | cons arg args =>
      have both := Bool.and_eq_true_iff.mp checked
      rw [argumentObligations, discharged_append, Argument.discharged both.1, ih both.2]
      rfl

def OriginalArguments (file : OriginalFile) (caller : Caller) (args : List Argument) : Prop :=
  ∀ arg ∈ args, Argument.Facts file caller arg

theorem arguments_evaluated {file caller args domains static reached flow state}
    (original : OriginalArguments file caller args)
    (checked : checkInputs (Argument.check caller static flow) domains args = true)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    (allowed : caller.Allows flow state) :
    ∃ values, evaluateInputs (Argument.evaluate caller reached state) args = some values ∧
      ArgumentsFit domains values := by
  apply inputs_sound _ checked
  intro domain arg member accepted
  exact Argument.evaluated (original arg member) accepted same safe allowed

/-- The resolved signature and the formal-order inputs/outputs are shared by
local and library calls. Source resolution, named ordering, and all writable
alias checks are supplied by the separate native procedure-call reading. -/
structure Payload where
  signature : ScalarProcedures.Signature
  inputs : List Argument
  outputs : List Target

def Payload.inputTypes (p : Payload) := ScalarProcedures.inputTypes p.signature.formals
def Payload.outputTypes (p : Payload) := ScalarProcedures.outputTypes p.signature.formals

def Payload.obligations (p : Payload) (caller : Caller) (static : Bodies) (flow : Flow) : List Obligation :=
  argumentObligations caller static flow p.inputTypes p.inputs ++ targetsObligations p.outputTypes p.outputs

def Payload.check (p : Payload) (caller : Caller) (static : Bodies) (flow : Flow) : Option (List Obligation) :=
  if checkInputs (Argument.check caller static flow) p.inputTypes p.inputs &&
      ScalarProcedures.checkTargets caller.analysis caller.booleans p.outputTypes p.outputs then
    some (p.obligations caller static flow)
  else none

theorem Payload.checked {p caller static flow checks}
    (checked : Payload.check p caller static flow = some checks) :
    checkInputs (Argument.check caller static flow) p.inputTypes p.inputs = true ∧
      ScalarProcedures.checkTargets caller.analysis caller.booleans p.outputTypes p.outputs = true ∧
      checks = p.obligations caller static flow := by
  unfold check at checked
  split at checked
  · rename_i good
    exact ⟨(Bool.and_eq_true_iff.mp good).1, (Bool.and_eq_true_iff.mp good).2, (Option.some.inj checked).symm⟩
  · contradiction

theorem Payload.discharged {p caller static flow checks}
    (checked : Payload.check p caller static flow = some checks) : Predicate.discharged checks = true := by
  obtain ⟨inputs, targets, rfl⟩ := Payload.checked checked
  rw [obligations, discharged_append, argumentObligations_discharged inputs, targets_obligations_discharge targets]
  rfl

def Payload.evaluateInputs (p : Payload) (caller : Caller) (bodies : Bodies) (state : State) : Option (List ScalarFunctions.Value) :=
  Occurrence.evaluateInputs (Argument.evaluate caller bodies state) p.inputs

theorem Payload.inputs_evaluated {p : Payload} {file caller static reached flow state checks}
    (original : OriginalArguments file caller p.inputs)
    (checked : p.check caller static flow = some checks) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    (allowed : caller.Allows flow state) :
    ∃ values, p.evaluateInputs caller reached state = some values ∧ ArgumentsFit p.inputTypes values :=
  arguments_evaluated original (Payload.checked checked).1 same safe allowed

/-- The earlier local environment supplies the already proved result domain.
Every mixed actual is evaluated in the one incoming caller state. -/
theorem Payload.local_results {p : Payload} {file caller static reached flow state checks identity}
    {procedures : ScalarProcedures.Environment} (valid : procedures.Valid)
    (found : ScalarProcedures.lookup procedures.signatures identity = some p.signature)
    (original : OriginalArguments file caller p.inputs)
    (checked : p.check caller static flow = some checks) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    (allowed : caller.Allows flow state) :
    ∃ values, p.evaluateInputs caller reached state = some values ∧
      ArgumentsFit p.outputTypes (procedures.values identity values) := by
  obtain ⟨values, evaluated, fitting⟩ := p.inputs_evaluated original checked same safe allowed
  exact ⟨values, evaluated, valid identity p.signature found values fitting⟩

/-- A library call also returns a frame satisfying its declared state schema;
the source/runtime join still applies its exact write footprint and copyback. -/
theorem Payload.package_results {p : Payload} {file caller static reached flow state checks identity schema globals}
    {procedures : SharedEnvironment} (valid : procedures.Typed schema) (globalsFit : schema.Fits globals)
    (found : lookupRoutine procedures.signatures identity = some (.procedure p.signature))
    (original : OriginalArguments file caller p.inputs)
    (checked : p.check caller static flow = some checks) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound (caller.Allows f))
    (allowed : caller.Allows flow state) :
    ∃ values, p.evaluateInputs caller reached state = some values ∧
      schema.Fits (procedures.procedures identity globals values).1 ∧
      ArgumentsFit p.outputTypes (procedures.procedures identity globals values).2 := by
  obtain ⟨values, evaluated, fitting⟩ := p.inputs_evaluated original checked same safe allowed
  exact ⟨values, evaluated, valid.procedures identity p.signature found globals globalsFit values fitting⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCall
