module

public import Silver.StaticTaskPrefix
public import Silver.ScalarFunctionComposition
public import Silver.ScalarProcedureExecution
public import Silver.PredicateChecks

@[expose] public section

/-! The caller of the entry also publishes. The feeder may execute the entry
body on that caller's behalf. The three protected completions are installed
in source order. The ordinary function runs with no earlier callable or
captured state. -/
namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open ScalarFunctions (Frame Value ArgumentsFit Target)
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)
open ScalarProcedures (World)

def integer : ScalarFunctions.ScalarType := .integer .full
def feedSignature : ScalarProcedures.Signature := ⟨[]⟩
def takeSignature : ScalarProcedures.Signature := ⟨[⟨.output, integer⟩]⟩
def publishSignature : ScalarProcedures.Signature := ⟨[⟨.input, integer⟩]⟩
def computeSignature : ScalarFunctions.Signature := ⟨[integer], integer⟩

/-- Private computation receives only the evaluated arguments. Preserve
the original partial interpreter and the complete check inventory. The
interface admits no caller state, implicit input, or successful I/O. -/
structure Computation where
  signature : ScalarFunctions.Signature
  run : List Value → Option ScalarProcedures.Return
  checks : List Predicate.Check

structure Computation.Checked (f : Computation) : Prop where
  total : ∀ args, ArgumentsFit f.signature.formals args →
    ∃ value, f.run args = some ⟨[value], []⟩ ∧ f.signature.result.Contains value
  fragment : ∀ check ∈ f.checks, check.InFragment

theorem Computation.Checked.discharge {f : Computation} (checked : f.Checked) :
    Semantics.discharge (f.checks.map Predicate.Check.toObligation) = true ∧
    ∃ steps, steps ≤ f.checks.length + 1 ∧
      Semantics.DischargeSteps (f.checks.map Predicate.Check.toObligation) true steps := by
  have proved : Semantics.discharge (f.checks.map Predicate.Check.toObligation) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    obtain ⟨check, present, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (checked.fragment check present)
  obtain ⟨steps, limit, ran⟩ := Semantics.discharge_terminates (f.checks.map Predicate.Check.toObligation)
  rw [proved] at ran
  exact ⟨proved, steps, by simpa only [List.length_map] using limit, ran⟩

/-- Standalone scalar definitions instantiate the same worker interface.
The original package reader supplies its own source-checked instantiation. -/
def Computation.ofDefinition (d : ScalarFunctions.Definition) : Computation :=
  ⟨d.signature, fun args => (d.checkedExecute .empty args).map fun value =>
    ⟨[value], (d.executeBody .empty args).effects⟩,
    (d.obligations []).map Predicate.Check.path⟩

theorem Computation.definition_checked {d : ScalarFunctions.Definition} (checked : d.Checked []) :
    (ofDefinition d).Checked := by
  constructor
  · intro args typed
    obtain ⟨fit, ran, silent, _⟩ :=
      d.execution_sound ScalarFunctions.Environment.empty_valid checked args typed
    exact ⟨d.execute .empty args, by simp only [ofDefinition, ran, silent, Option.map_some], fit⟩
  · intro check member
    obtain ⟨obligation, present, rfl⟩ := List.mem_map.mp member
    exact List.all_eq_true.mp (d.obligations_discharge checked) obligation present

structure Program where
  schema : StateSchema
  operations : List Body
  barrier : Nat
  compute : Computation
  workerFirst : Bool

structure Program.Checked (p : Program) : Prop where
  valid : p.schema.Valid
  actions : ∀ id body, lookupRoutine p.operations id = some body → CheckedAction p.schema body
  cell : ∃ initial, ⟨.boolean p.barrier, .boolean, .boolean initial⟩ ∈ p.schema
  feed : ∃ body, lookupRoutine p.operations 1 = some body ∧ body.signature = .procedure feedSignature
  take : ∃ body, lookupRoutine p.operations 2 = some body ∧ body.signature = .procedure takeSignature
  publish : ∃ body, lookupRoutine p.operations 3 = some body ∧ body.signature = .procedure publishSignature
  signature : p.compute.signature = computeSignature
  function : p.compute.Checked

def Program.Open (p : Program) (store : Frame) : Prop := store.booleans p.barrier = true

inductive Choice
  | feeder | worker | environment
  deriving DecidableEq

def Program.worker (p : Program) : Fin 2 := if p.workerFirst then 0 else 1
def Program.feeder (p : Program) : Fin 2 := if p.workerFirst then 1 else 0

def Program.resolve (p : Program) : StaticTasks.Choice 2 → Choice
  | .worker i => if i = p.worker then .worker else .feeder
  | .environment => .environment

theorem Program.orders (p : Program) :
    p.worker ≠ p.feeder ∧ p.resolve (.worker p.worker) = .worker ∧
    p.resolve (.worker p.feeder) = .feeder ∧ ∀ i : Fin 2, i = p.worker ∨ i = p.feeder := by
  cases order : p.workerFirst <;> simp [worker, feeder, resolve, order] <;> omega

inductive Call
  | feed
  | take
  | publish (argument : Int)
  deriving DecidableEq

def Call.request : Call → Request
  | .feed => ⟨1, []⟩
  | .take => ⟨2, []⟩
  | .publish y => ⟨3, [.integer y]⟩

def Call.signature : Call → ScalarProcedures.Signature
  | .feed => feedSignature
  | .take => takeSignature
  | .publish _ => publishSignature

def Call.Typed : Call → Prop
  | .publish y => Integer.InRange y
  | _ => True

structure Visit where
  call : Call
  result : Observation

def Visit.request (v : Visit) : Request := v.call.request

/-- Raw dispatch contains no safety certificate. In particular a failed
computation cannot silently become a wait or an empty output tuple. -/
def Program.Dispatch (p : Program) (world : World) (before : Frame) (call : Call)
    (result : Observation) : Prop :=
  ∃ body, lookupRoutine p.operations call.request.identity = some body ∧
    body.dispatch p.schema world before call.request.arguments = some (result.store, result.returned)

variable {p : Program} {world : World} {before : Frame} {call : Call} {result : Observation}

theorem Program.Checked.slot (checked : p.Checked) (c : Call) :
    ∃ body, lookupRoutine p.operations c.request.identity = some body ∧
      body.signature = .procedure c.signature := by
  cases c with
  | feed => exact checked.feed
  | take => exact checked.take
  | publish => exact checked.publish

theorem Program.Checked.action (checked : p.Checked) (permitted : world.Fits)
    (fits : p.schema.Fits before) (typed : call.Typed) :
    ∃ observation, ActionAt p.schema world p.operations before call.request observation := by
  obtain ⟨body, found, signature⟩ := checked.slot call
  apply execute_action checked.valid permitted checked.actions fits
  refine ⟨body, found, ?_⟩
  rw [signature]
  cases call with
  | feed | take => exact True.intro
  | publish => exact ⟨typed, True.intro⟩

theorem Program.Checked.actual (checked : p.Checked) (permitted : world.Fits)
    (fits : p.schema.Fits before) (typed : call.Typed)
    (dispatch : p.Dispatch world before call result) :
    ActionAt p.schema world p.operations before call.request result := by
  obtain ⟨obs, action⟩ := checked.action permitted fits typed
  obtain ⟨_, found, _, ran, _⟩ := action.performed
  obtain ⟨_, selected, invoked⟩ := dispatch
  cases Option.some.inj (selected.symm.trans found)
  have same := Option.some.inj (ran.symm.trans invoked)
  cases result
  cases obs
  cases same
  exact action

theorem Program.Checked.dispatch (checked : p.Checked) (permitted : world.Fits)
    (fits : p.schema.Fits before) (typed : call.Typed) :
    ∃ observation, p.Dispatch world before call observation ∧
      ArgumentsFit (ScalarProcedures.outputTypes call.signature.formals) observation.returned.outputs := by
  obtain ⟨observation, action⟩ := checked.action permitted fits typed
  obtain ⟨body, found, _, invoked, returned, _⟩ := action.performed
  obtain ⟨_, selected, signature⟩ := checked.slot call
  cases Option.some.inj (selected.symm.trans found)
  rw [signature] at returned
  exact ⟨observation, ⟨body, found, invoked⟩, returned⟩

theorem Program.Checked.deliver (checked : p.Checked) (permitted : world.Fits)
    (fits : p.schema.Fits before) :
    ∃ observation x, p.Dispatch world before .take observation ∧
      observation.returned.outputs = [.integer x] := by
  obtain ⟨result, invoked, returned⟩ := checked.dispatch (call := .take) permitted fits True.intro
  change ArgumentsFit [integer] result.returned.outputs at returned
  cases outputs : result.returned.outputs with
  | nil => rw [outputs] at returned; contradiction
  | cons value rest =>
    rw [outputs] at returned
    obtain ⟨contained, empty⟩ := returned
    have same := List.length_eq_zero_iff.mp empty.length_eq.symm
    subst rest
    cases value with
    | integer x => exact ⟨result, x, invoked, outputs⟩
    | _ => contradiction

theorem Program.Checked.delivered (checked : p.Checked) {x : Int}
    (actual : ActionAt p.schema world p.operations before Call.take.request result)
    (outputs : result.returned.outputs = [.integer x]) : Integer.InRange x := by
  obtain ⟨_, found, _, _, returned, _⟩ := actual.performed
  obtain ⟨_, selected, signature⟩ := checked.slot .take
  cases Option.some.inj (selected.symm.trans found)
  rw [signature, outputs] at returned
  exact returned.1

/-- A private invocation is checked on the whole GNAT Integer domain. Its
only argument is the value copied back by the caller, even if the protected
frame has changed any number of times in the meantime. -/
def Program.Evaluates (p : Program) (x y : Int) : Prop :=
  p.compute.run [.integer x] = some ⟨[.integer y], []⟩

theorem Program.Checked.evaluation (checked : p.Checked) {x : Int} (input : Integer.InRange x) :
    ∃ y, p.Evaluates x y ∧ Integer.InRange y := by
  have typed : ArgumentsFit p.compute.signature.formals [.integer x] := by
    rw [checked.signature]
    exact ⟨input, True.intro⟩
  obtain ⟨value, ran, fit⟩ := checked.function.total _ typed
  rw [checked.signature] at fit
  cases value with
  | integer y => exact ⟨y, ran, fit⟩
  | _ => contradiction

theorem Program.Checked.evaluated (checked : p.Checked) {x y : Int} (input : Integer.InRange x)
    (ran : p.Evaluates x y) : Integer.InRange y := by
  obtain ⟨z, actual, fit⟩ := checked.evaluation input
  cases Option.some.inj (actual.symm.trans ran)
  exact fit

/-- Two uninitialized private Integer locals. They have distinct storage
identities and are writable. A program position below determines when a read
is possible. The analysis here is used only for the writable target checks. -/
def localAnalysis : Integer.Analysis :=
  let writable := fun i : Nat => decide (i = 1 ∨ i = 2)
  ⟨fun i => if writable i then some .full else none, writable, fun _ => false, writable⟩

def requestTarget : Target := .integer 1 .full
def candidateTarget : Target := .integer 2 .full

theorem request_checked :
    ScalarProcedures.checkTargets localAnalysis {} [integer] [requestTarget] = true := by decide

theorem candidate_checked : candidateTarget.check localAnalysis {} integer = true := by decide

theorem copy_checked (locals : ScalarFunctions.State) {x : Int} (fits : Integer.InRange x) :
    ScalarProcedures.checkedCopyBack [requestTarget] [.integer x] locals =
      some (requestTarget.write (.integer x) locals) :=
  ScalarProcedures.checkedCopyBack_agrees request_checked ⟨fits, True.intro⟩

theorem assign_checked (locals : ScalarFunctions.State) {y : Int} (fits : Integer.InRange y) :
    candidateTarget.checkedWrite (.integer y) locals =
      some (candidateTarget.write (.integer y) locals) :=
  Target.checkedWrite_agrees candidate_checked fits

end Silver.Packages.ProtectedObjects.ScalarWorkers
