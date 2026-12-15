module

public import Silver.ProtectedPackageIteration
public import Silver.ApplicationPackageDeclarationsLoopSimulation
public import Silver.ProtectedPackageSpecificationSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Native
open Compose PackageBindings ApplicationNative ApplicationPackageDeclarations Control SpecificationNative
open ApplicationPackageProcedure (ProcedureCalls)

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
attribute [local irreducible] Statement.eval packageStep

private abbrev Context := Source × SpecificationState
private def context (store : Locals) : Context := (store .source "text", projectState store)

private def observe (reader : BooleanElaboration.Native.Reader) (current : Context) : Observation Context SpecificationResult :=
  observeStep current.1 (fun source state => .next (source, state)) .returned
    (fun source state => .exited (source, state)) (packageStep reader current.1 current.2)

private def terminalValue (reader : BooleanElaboration.Native.Reader) : Observation Context SpecificationResult → Option SpecificationResult
  | .next _ => none
  | .returned result => some result
  | .exited (source, state) => some (finishSpecification (modelSpecificationCalls reader) source state)

private theorem observed (reader : BooleanElaboration.Native.Reader) (source : Source) (state : SpecificationState) :
    ∃ terminal, Observation.Run (observe reader) (source, state) terminal ∧
      terminalValue reader terminal = some (packageLoop reader source state) := by
  rw [packageLoop]
  split
  · rename_i result step
    exact ⟨.returned result, .returned (by simp only [observe, step, observeStep]), rfl⟩
  · rename_i final step
    exact ⟨.exited (source, final), .exited (by simp only [observe, step, observeStep]), rfl⟩
  · rename_i following step
    obtain ⟨terminal, run, value⟩ := observed reader source following
    exact ⟨terminal, .next (by simp only [observe, step, observeStep]) run, value⟩
termination_by source.length + 1 - state.exports.position
decreasing_by
  obtain ⟨advance, bound⟩ := package_step_progress (reader := reader) (text := source) (state := state) ‹_›
  omega

private theorem unique_terminal {step : σ → Observation σ ρ} {start left right}
    (a : Observation.Run step start left) (b : Observation.Run step start right) : left = right := by
  induction a with
  | returned one =>
    cases b with
    | returned two => exact one.symm.trans two
    | exited two | next two _ => cases one.symm.trans two
  | exited one =>
    cases b with
    | exited two => exact one.symm.trans two
    | returned two | next two _ => cases one.symm.trans two
  | next one _ ih =>
    cases b with
    | returned two | exited two => cases one.symm.trans two
    | next two tail =>
      cases Observation.next.inj (one.symm.trans two)
      exact ih tail

private theorem agrees (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (store : Locals) :
    (packageIteration.step (functions (modelSpecificationCalls reader)) (modelProcedures reader other) backing store).project
      context projectResult = observe reader (context store) := by
  have mapped (transfer : Transfer) : transfer.project context projectResult =
      transfer.resume (fun s => .next (context s)) (fun s => .returned (projectResult s)) (fun s => .exited (context s)) := by
    cases transfer <;> rfl
  rw [mapped, Statement.resume_step]
  exact package_iteration_observation (α := Observation Context SpecificationResult) reader other backing store
    (fun source state => .next (source, state)) .returned (fun source state => .exited (source, state))

private def sourceLoop (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (result : SpecificationResult) (store : Locals) : Prop :=
  let calls := functions (modelSpecificationCalls reader)
  let procedures := modelProcedures reader other
  ∃ terminal, LoopExec (packageIteration.step calls procedures backing) store terminal ∧
    match terminal with
    | .returned last => result = projectResult last
    | .exited last => SpecificationNative.finish.eval calls procedures backing last
        (fun s => result = projectResult s) (fun s => result = projectResult s) (fun _ => False)
    | .next _ => False

private theorem loop_result (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls)
    (backing : Backing) (result : SpecificationResult) (store : Locals) :
    sourceLoop reader other backing result store ↔ result = packageLoop reader (store .source "text") (projectState store) := by
  let calls := modelSpecificationCalls reader
  let procedures := modelProcedures reader other
  let accept := fun observation => some result = terminalValue reader observation
  have terminal (t : Transfer) :
      (match t with
      | .returned last => result = projectResult last
      | .exited last => SpecificationNative.finish.eval (functions calls) procedures backing last
          (fun s => result = projectResult s) (fun s => result = projectResult s) (fun _ => False)
      | .next _ => False) = accept (t.project context projectResult) := by
    cases t with
    | next last => simp [accept, Transfer.project, terminalValue]
    | returned last => simp [accept, Transfer.project, terminalValue]
    | exited last =>
      dsimp only
      rw [finish_meaning calls procedures backing last (fun value => result = value)]
      simp [accept, Transfer.project, terminalValue, context, calls]
  refine Iff.trans (b := ∃ t, LoopExec (packageIteration.step (functions calls) procedures backing) store t ∧
    accept (t.project context projectResult)) ?_ ?_
  · constructor
    · rintro ⟨t, run, final⟩
      exact ⟨t, run, (terminal t).mp final⟩
    · rintro ⟨t, run, final⟩
      exact ⟨t, run, (terminal t).mpr final⟩
  rw [LoopExec.observe_iff context projectResult (agrees reader other backing) store accept]
  obtain ⟨actual, run, value⟩ := observed reader (store .source "text") (projectState store)
  constructor
  · rintro ⟨another, reported, valid⟩
    have same := unique_terminal run reported
    subst another
    exact Option.some.inj (valid.trans value)
  · rintro rfl
    exact ⟨actual, run, value.symm⟩

/-- On every original parameter value, all intermediate stores executing the
typed package procedure give the total reader result. Both returns from a
failed declaration and exits through the closing identifier are observed. -/
theorem package_body_exec (reader : BooleanElaboration.Native.Reader) (other : ProcedureCalls) (backing : Backing)
    (prior : Locals) (source : Source) (info : Metadata) (result : SpecificationResult) :
    packageBody.Exec (functions (modelSpecificationCalls reader)) (modelProcedures reader other) backing
      (inputLocals prior source info) (fun store => result = projectResult store) ↔
        result = readPackage reader source info := by
  let calls := modelSpecificationCalls reader
  let procedures := modelProcedures reader other
  change entry.eval (functions calls) procedures backing
    (SpecificationNative.body.declarations.foldl (Declaration.eval (functions calls)) (inputLocals prior source info))
    (sourceLoop reader other backing result) (fun store => result = projectResult store) (fun _ => False) ↔ _
  have eq : sourceLoop reader other backing result = fun store =>
      result = packageLoop reader (store .source "text") (projectState store) :=
    funext (fun store => propext (loop_result ..))
  rw [eq, entry_meaning calls procedures backing prior source info
    (fun text state => result = packageLoop reader text state) (fun value => result = value) (fun _ => False)]
  unfold readPackage
  cases specificationStart calls source info <;> rfl

end Silver.Packages.ProtectedObjects.Specification.Native
