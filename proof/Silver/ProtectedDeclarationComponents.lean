module

public import Silver.ProtectedDeclarationObservations
public import Silver.ProtectedDeclarationLoop

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative
open Compose ApplicationNative ApplicationPackageDeclarations Control
open ApplicationPackageProcedure (ProcedureCalls)

abbrev Context := Source × State

def rank (ctx : Context) := ctx.1.length + 1 - ctx.2.inner.position

theorem transfer_observation (transfer : Transfer) : transfer.project context result =
    transfer.resume (fun s => .next (context s)) (fun s => .returned (result s)) (fun s => .exited (context s)) := by
  cases transfer <;> rfl

def fieldStep (reader : BooleanElaboration.Native.Reader) (ctx : Context) : Observation Context SpecificationResult :=
  if tokenAfter ctx.1 ctx.2.inner.position (.word "end") = 0 then
    fieldObservation ctx.1 (componentStep (modelReaders reader) ctx.1 ctx.2)
  else .exited ctx

theorem field_agrees (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (store : Locals) :
    (whileStep (functions reader) (procedures other) backing componentsGuard component store).project context result =
      fieldStep reader (context store) := by
  unfold whileStep fieldStep
  have same : componentsGuard.eval (functions reader) store = true ↔
      tokenAfter (context store).1 (context store).2.inner.position (.word "end") = 0 := component_guard ..
  by_cases inside : componentsGuard.eval (functions reader) store = true
  · rw [ite_eq_left inside, ite_eq_left (same.mp inside)]
    rw [transfer_observation, Statement.resume_step]
    exact component_observation reader other backing store inside
  · rw [ite_eq_right inside, ite_eq_right (fun condition => inside (same.mpr condition))]
    rfl

/-- Predicted final output at an actual cursor, and the output produced by the
Ada code following a normal loop exit, determine every terminal native run. -/
def Transition (measure : Context → Nat) (predict leave : Context → SpecificationResult)
    (current : Context) : Observation Context SpecificationResult → Prop
  | .next next => measure next < measure current ∧ predict next = predict current
  | .returned last => last = predict current
  | .exited last => leave last = predict current

theorem context_loop {native : Locals → Transfer} {step : Context → Observation Context SpecificationResult}
    (agree : ∀ store, (native store).project context result = step (context store))
    (predict leave : Context → SpecificationResult)
    (transition : ∀ current, Transition rank predict leave current (step current))
    (store : Locals) (wanted : SpecificationResult) :
    (∃ t, LoopExec native store t ∧ terminalValue result (fun s => leave (context s)) t = some wanted) ↔
      wanted = predict (context store) := by
  apply measured_loop (fun s => rank (context s)) (fun s => predict (context s)) result (fun s => leave (context s))
  intro current
  have property := transition (context current)
  rw [← agree current] at property
  cases eqn : native current <;> rw [eqn] at property <;> exact property

theorem while_value (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls) (backing : Backing)
    (test : E .truth) (body : S) (step : Context → Observation Context SpecificationResult)
    (agree : ∀ store, (whileStep (functions reader) (procedures other) backing test body store).project context result =
      step (context store))
    (predict leave : Context → SpecificationResult)
    (transition : ∀ current, Transition rank predict leave current (step current))
    (next : Locals → Prop) (wanted : SpecificationResult)
    (after_exit : ∀ store, next store ↔ wanted = leave (context store)) (store : Locals) :
    whileExec (functions reader) (procedures other) backing test body next (fun s => wanted = result s) store ↔
      wanted = predict (context store) := by
  refine Iff.trans ?_ (context_loop agree predict leave transition store wanted)
  constructor
  · rintro ⟨t, run, ok⟩
    refine ⟨t, run, ?_⟩
    cases t with
    | next s => exact False.elim ok
    | returned s => exact congrArg some ok.symm
    | exited s => exact congrArg some ((after_exit s).mp ok).symm
  · rintro ⟨t, run, ok⟩
    refine ⟨t, run, ?_⟩
    cases t with
    | next s => cases ok
    | returned s => exact (Option.some.inj ok).symm
    | exited s => exact (after_exit s).mpr (Option.some.inj ok).symm

def fieldsValue (reader : BooleanElaboration.Native.Reader) (ctx : Context) :=
  readComponents reader ctx.1 ctx.2

def footerValue (ctx : Context) := Specification.finish ctx.1 ctx.2

theorem field_transition (reader : BooleanElaboration.Native.Reader) (ctx : Context) :
    Transition rank (fieldsValue reader) footerValue ctx (fieldStep reader ctx) := by
  obtain ⟨source, state⟩ := ctx
  unfold fieldStep
  dsimp only
  by_cases inside : tokenAfter source state.inner.position (.word "end") = 0
  · rw [ite_eq_left inside]
    cases step : componentStep (modelReaders reader) source state with
    | rejected info =>
      change rejectedSpecification info = readComponents reader source state
      rw [readComponents, step]
    | finished last =>
      change last = readComponents reader source state
      rw [readComponents, step]
    | next next =>
      obtain ⟨advanced, bounded⟩ := component_progress (reader := reader) step
      change source.length + 1 - next.inner.position < source.length + 1 - state.inner.position ∧
        readComponents reader source next = readComponents reader source state
      refine ⟨by omega, ?_⟩
      conv => rhs; rw [readComponents, step]
  · rw [ite_eq_right inside]
    have stopped : componentStep (modelReaders reader) source state = .finished (Specification.finish source state) := by
      dsimp only [componentStep]
      exact ite_eq_left inside
    change Specification.finish source state = readComponents reader source state
    rw [readComponents, stopped]

theorem fields_exec (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls) (backing : Backing)
    (store : Locals) (wanted : SpecificationResult) :
    whileExec (functions reader) (procedures other) backing componentsGuard component
      (fun s => finish.eval (functions reader) (procedures other) backing s
        (fun last => wanted = result last) (fun last => wanted = result last) (fun _ => False))
      (fun last => wanted = result last) store ↔ wanted = fieldsValue reader (context store) := by
  let done_ := fun last => wanted = result last
  have footer (s : Locals) : finish.eval (functions reader) (procedures other) backing s done_ done_ (fun _ => False) =
      (wanted = footerValue (context s)) := by
    unfold footerValue finish Specification.finish finishWith
    decl_values
    decl_lookups
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', or_assoc]
    split <;> rfl
  exact while_value reader other backing componentsGuard component (fieldStep reader)
    (field_agrees reader other backing) (fieldsValue reader) footerValue (field_transition reader)
    _ wanted (fun s => Iff.of_eq (footer s)) store

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
