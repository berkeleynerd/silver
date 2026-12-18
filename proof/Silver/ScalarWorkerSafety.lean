module

public import Silver.ScalarWorkerSafetyHistory

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open ScalarProcedures (World)

variable {p : Program} {world : World} {s t : State} {pick : Choice} {event : Option Visit}

def State.Owns (s : State) : Choice → Prop
  | .worker => s.worker.Owns
  | .feeder => s.feeder.Owns
  | .environment => False

/-- Default task and protected-object priorities on the selected Linux
runtime. The relation imposes no scheduling preference on enabled tasks. -/
def State.priority (s : State) : Choice → Nat
  | .worker => match s.worker with
    | .holding | .publishing _ _ => 97
    | _ => 48
  | .feeder => match s.feeder with
    | .holding | .servicing | .releasing => 97
    | _ => 48
  | .environment => 48

theorem Step.acquired (step : Step p world s pick event t)
    (prior : ¬s.Owns pick) (acquired : t.Owns pick) :
    s.Free ∧ event = none ∧ s.store = t.store ∧ s.locals = t.locals ∧
      s.priority pick = 48 ∧ t.priority pick = 97 := by
  cases step with
  | acquireFeed phase free | acquireTake phase free | acquirePublish phase free =>
    exact ⟨free, rfl, rfl, rfl, by simp [State.priority, phase], rfl⟩
  | retain phase | service phase => simp [State.Owns, Feeder.Owns, phase] at prior
  | waitFeed | waitTake | blocked | waitPublish | await => exact (prior acquired).elim
  | _ => simp [State.Owns, Feeder.Owns, Worker.Owns] at acquired

/-- A publication is a separate protected action. The argument is fixed
before submission. Dispatch runs on the frame at the new acquisition. -/
theorem Step.publication {y : Int} {result : Observation}
    (step : Step p world s pick (some ⟨.publish y, result⟩) t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s) :
    pick = .worker ∧ ¬s.feeder.Owns ∧ s.locals.integers 2 = y ∧
    (∃ x, s.worker = .publishing x y ∧ s.locals.integers 1 = x ∧ p.Evaluates x y) ∧
    ActionAt p.schema world p.operations s.store (Call.publish y).request result ∧
    t.worker = .ready ∧ t.store = result.store := by
  have effect := (step.safe checked permitted before).2
  cases step with
  | publish phase =>
    obtain ⟨_, request, computed, _, assigned⟩ := before.atWorker phase
    exact ⟨rfl, fun lock => before.exclusive lock (by simp [phase, Worker.Owns]), assigned,
      ⟨_, phase, request, computed⟩, effect.2, rfl, rfl⟩

private theorem Step.feeder_paused (step : Step p world s .feeder event t) (same : t = s) :
    s.worker.Owns := by
  cases step with
  | waitFeed phase busy =>
    apply Classical.byContradiction
    exact fun free => busy ⟨by simp [phase, Feeder.Owns], free⟩
  | activateFeeder phase | submitFeed phase | acquireFeed phase | feed phase
  | retain phase | service phase | unlock phase =>
    have changed := congrArg State.feeder same
    simp [phase] at changed

private theorem Step.worker_holding (step : Step p world s .worker event t) (held : s.worker.Owns) :
    t ≠ s := by
  intro same
  cases step with
  | enqueue phase | take phase | publish phase =>
    have changed := congrArg State.worker same
    simp [phase] at changed
  | activateWorker phase | submitTake phase | waitTake phase | acquireTake phase | blocked phase
  | resume phase | copyBack phase | compute phase | assign phase | submitPublish phase
  | waitPublish phase | acquirePublish phase =>
    simp [phase, Worker.Owns] at held

/-- Some task can advance. This says nothing about whether the scheduler
chooses that task, when an action completes, or whether the barrier opens. -/
theorem Program.Checked.progress (checked : p.Checked) (permitted : world.Fits) (safe : Safe p s) :
    ∃ choice event t, choice ≠ .environment ∧ Step p world s choice event t ∧ t ≠ s := by
  by_cases held : s.worker.Owns
  · obtain ⟨event, t, step⟩ := checked.step permitted safe .worker
    exact ⟨.worker, _, _, by decide, step, step.worker_holding held⟩
  · obtain ⟨event, t, step⟩ := checked.step permitted safe .feeder
    exact ⟨.feeder, _, _, by decide, step, fun same => held (step.feeder_paused same)⟩

structure Safety (p : Program) : Prop where
  checked : p.Checked
  schedules : ∀ world : World, world.Fits → ∀ schedule,
    ∃ visits final, Prefix p world p.initial schedule visits final
  ordered : ∀ world : World, world.Fits → ∀ (schedule : List (StaticTasks.Choice 2)) locals,
    ∃ visits final, Prefix p world (p.initialWith locals) (schedule.map p.resolve) visits final
  prefixes : ∀ world : World, world.Fits → ∀ schedule visits final,
    Prefix p world p.initial schedule visits final →
    Safe p final ∧
    History p.schema world p.operations p.initial.store
      (visits.map Visit.request) (visits.map Visit.result) final.store ∧
    Transfer p none visits final.worker.pending ∧
    (∀ visit ∈ visits, p.schema.Fits visit.result.store ∧ visit.result.returned.events = []) ∧
    (final.queue p).length ≤ 1 ∧
    ∃ choice event next, choice ≠ .environment ∧ Step p world final choice event next ∧ next ≠ final
  function : ∀ x, Integer.InRange x → ∃ y, p.Evaluates x y ∧ Integer.InRange y
  discharged : Semantics.discharge (p.compute.checks.map Predicate.Check.toObligation) = true ∧
    ∃ steps, steps ≤ p.compute.checks.length + 1 ∧
      Semantics.DischargeSteps (p.compute.checks.map Predicate.Check.toObligation) true steps

theorem Program.Checked.safety (checked : p.Checked) : Safety p := by
  refine ⟨checked, fun _ permitted => checked.run permitted checked.initial,
    fun _ permitted _ locals => checked.run permitted (checked.initialWith locals) _,
    ?_, fun _ input => checked.evaluation input, checked.function.discharge⟩
  intro world permitted schedule visits final run
  obtain ⟨safe, history, transfers⟩ := run.safe checked permitted checked.initial
  exact ⟨safe, history, transfers,
    fun visit member => history.actions_fit _ (List.mem_map.mpr ⟨visit, member, rfl⟩),
    final.queue_bound p, checked.progress permitted safe⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers
