module

public import Silver.ScalarControlOrdinaryWorkerArms
public import Silver.ScalarControlOrdinaryWorkerSequence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate BodyNative ApplicationPackages ControlBlocks Initializers.MainPhysical ConditionNative.Reached

private theorem worker_loop {file} {p : OriginalBody file} {run scope before} {lib : PhysicalLibrary}
    (prior : WorkerCalls lib.toPhysicalWorkers p run)
    (input : PhysicalEntry lib.toPhysicalWorkers p scope before) (lengths : PhysicalLengths p)
    (node : sourceStep p ⟨.loopBody, scope, before⟩ = stepWith p run .loopBody scope before)
    (success : (Loop.statement .ordinary (p.loopSite scope before) (loopChildren run scope)).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p ⟨.loopBody, scope, before⟩
      (Loop.statement .ordinary (p.loopSite scope before) (loopChildren run scope)) := by
  let site := p.loopSite scope before
  let calls := loopChildren run scope
  obtain ⟨r, src⟩ := Loop.source success
  let inner := p.innerScope scope before r
  let inside := calls.run site r
  obtain ⟨h, chosen, checked, allowed, _, _, frame⟩ :=
    input.entry.loopEntryFrame src.opened (input.place.flow _) (input.place.lengths _)
  have typed := chosen.workerBounds allowed input.entry.model (lengths _) input.workers input.entry.arrays
    input.entry.started input.entry.bounded
  have entered : p.Entry inner (site.enter r) := frame p.layout
    (input.entry.loopCaller input.place.role input.place.states (site.binder_after allowed input.entry.bounded))
  have worker : PhysicalEntry lib.toPhysicalWorkers p inner (site.enter r) :=
    ⟨input.place.inner before r, entered, input.family,
      site.inner_valid (c := p.native scope) input.entry.model input.context allowed typed,
      checked.enter_validFlow (c := p.native scope) input.entry.model input.context input.flow typed⟩
  obtain ⟨within, visited⟩ := prior (.read .endOnly) inner (site.enter r) worker trivial src.exit_fields.2.2.2.2
  have advances : before.scan.position < inside.scan.position := of_decide_eq_true src.child
  have finish : before.scan.position < (Loop.ending site r inside).scan.position := src.ended ▸ src.advanced
  have goes : ¬ (inside.scan.position ≤ before.scan.position ∨ (Loop.ending site r inside).scan.position ≤ before.scan.position) :=
    fun v => v.elim (Nat.not_le_of_gt advances) (Nat.not_le_of_gt finish)
  have picked : sourceStep p ⟨.loopBody, scope, before⟩ =
      some (.iteration (site.inner r) (scope.ctx.scalarNames.length + 1) h ⟨.read .endOnly, inner, site.enter r⟩) := by
    rw [node]; simp only [stepWith, src.opened, bind, Option.bind_some, chosen.header_read]
    exact ite_eq_right goes
  refine ⟨?_, SourceTree.check_node input.workers picked visited⟩
  rw [src.exit_fields.1]
  change Predicate.Native.ValidFlow (p.native scope) (Loop.exitFacts scope.ctx before.scan.facts inside.scan.facts r.bounds r.definite)
  rw [← input.entry.model]
  exact Loop.exit_validFlow input.context input.flow within.1 r.bounds r.definite

private theorem worker_transition {file} (p : OriginalBody file) (site : Invocation) (run : BodyReader)
    (lib : PhysicalLibrary) (lengths : PhysicalLengths p) (sound : p.SoundCalls run) (prior : WorkerCalls lib.toPhysicalWorkers p run)
    (node : sourceStep p site = stepWith p run site.routine site.scope site.before)
    (input : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before) (pick : site.routine.Selected site.scope site.before)
    (success : (p.transition run site.routine site.scope site.before).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p site (p.transition run site.routine site.scope site.before) := by
  obtain ⟨routine, scope, before⟩ := site
  cases routine with
  | statement => exact worker_statement prior input node success
  | conditional => exact worker_conditional sound prior input lengths node pick success
  | alternative => exact worker_alternative sound prior input lengths node success
  | loopBody => exact worker_loop prior input lengths node success
  | read stop => exact worker_read sound prior input stop node success
  | tailModel stop => exact worker_tail sound prior input stop node success
  | tail stop =>
    obtain ⟨flow, child⟩ := prior (.tailModel stop) scope before input trivial success
    have follow : sourceStep p ⟨.tail stop, scope, before⟩ = some (.follow ⟨.tailModel stop, scope, before⟩) := node
    exact ⟨flow, SourceTree.check_node input.workers follow child⟩

/-- Every original ranked call, across all seven ordinary dispatch arms,
returns a valid native flow. Every decoder child carries the physical readers
on its own copied scope and incoming flow. -/
theorem native_workers {file} (p : OriginalBody file) (site : Invocation) (lib : PhysicalLibrary) (lengths : PhysicalLengths p)
    (input : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before) (pick : site.routine.Selected site.scope site.before)
    (success : (p.nativeRead site).scan.position ≠ 0) : ReturnedWorkers lib.toPhysicalWorkers p site (p.nativeRead site) := by
  rw [p.nativeRead_eq] at success ⊢
  let run := below file site p.nativeRead
  have sound : p.SoundCalls run := by
    intro routine scope before frame legal selected accepted
    by_cases earlier : (Invocation.mk routine scope before).weight file < site.weight file
    · have eqn : run routine scope before = p.nativeRead ⟨routine, scope, before⟩ := ite_eq_left earlier
      rw [eqn] at accepted ⊢; exact p.native_result _ frame legal selected accepted
    · have eqn : run routine scope before = Basic.invalid before := ite_eq_right earlier
      rw [eqn] at accepted; exact False.elim (accepted rfl)
  apply worker_transition p site run lib lengths sound _ rfl input pick success
  intro routine scope before current selected accepted
  let child : Invocation := ⟨routine, scope, before⟩
  by_cases earlier : child.weight file < site.weight file
  · have eqn : run routine scope before = p.nativeRead child := ite_eq_left earlier
    rw [eqn] at accepted ⊢
    exact native_workers p child lib lengths current selected accepted
  · have eqn : run routine scope before = Basic.invalid before := ite_eq_right earlier
    rw [eqn] at accepted; exact False.elim (accepted rfl)
termination_by site.weight file

theorem body_workers {file} (p : OriginalBody file) {scope before stop required code} (lib : PhysicalLibrary)
    (lengths : PhysicalLengths p) (input : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (success : (p.ordinary_scan scope before stop required).scan.position ≠ 0)
    (source : SourceTrace p scope before stop required code) :
    Predicate.Native.ValidFlow (p.native scope) (p.ordinary_scan scope before stop required).scan.facts ∧
      WorkerTrace lib.toPhysicalWorkers p ⟨.bodyCall stop required, scope, before⟩ code := by
  have pick : (Routine.bodyCall stop required).Selected scope before := by cases required <;> trivial
  have answer := native_workers p ⟨.bodyCall stop required, scope, before⟩ lib lengths input pick success
  exact ⟨answer.1, answer.2 code source⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
