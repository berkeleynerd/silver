module

public import Silver.ScalarWorkerExecutionSteps

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open ScalarFunctions (Frame)
open ScalarProcedures (World)

variable {p : Program} {world : World} {s t : State} {pick : Choice} {event : Option Visit}

private theorem Safe.moveFeeder (safe : Safe p s) {f : Feeder}
    (prior : s.feeder ≠ .servicing) (active : f ≠ .dormant) (clear : f ≠ .servicing)
    (lock : f.Owns → ¬s.worker.Owns) : Safe p {s with feeder := f} :=
  ⟨safe.fits, lock, fun main => ⟨active, (safe.activated main).2⟩,
    iff_of_false clear (fun due => prior (safe.service.mpr due)), safe.initialized⟩

private theorem Safe.moveWorker (safe : Safe p s)
    {w : Worker} {locals : ScalarFunctions.State} {store : Frame}
    (prior : s.worker ≠ .queued) (active : w ≠ .dormant) (lock : s.feeder.Owns → ¬w.Owns)
    (clear : ¬(w = .queued ∧ p.Open store)) (fit : p.schema.Fits store)
    (initialized : w.Fits p locals) : Safe p {s with worker := w, locals, store} :=
  ⟨fit, lock, fun main => ⟨(safe.activated main).1, active⟩,
    iff_of_false (fun held => prior (safe.service.mp held).1) clear, initialized⟩

private theorem Safe.privateStep (safe : Safe p s) {w : Worker} {locals : ScalarFunctions.State}
    (prior : s.worker ≠ .queued) (active : w ≠ .dormant) (lock : ¬w.Owns)
    (away : w ≠ .queued) (initialized : w.Fits p locals) :
    Safe p {s with worker := w, locals} :=
  safe.moveWorker prior active (fun _ => lock) (fun due => away due.1) safe.fits initialized

/-- Every observed dispatch recovers the actual checked package interpreter
run on the preceding shared frame. Private steps leave that frame alone. -/
theorem Step.safe (step : Step p world s pick event t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s) :
    Safe p t ∧ match event with
      | none => t.store = s.store
      | some visit => t.store = visit.result.store ∧
          ActionAt p.schema world p.operations s.store visit.request visit.result := by
  cases step with
  | main enabled =>
    exact ⟨⟨before.fits, before.exclusive, fun _ => enabled.2, before.service, before.initialized⟩, rfl⟩
  | waitFeed | waitTake | blocked | waitPublish | await => exact ⟨before, rfl⟩
  | activateFeeder phase | submitFeed phase | unlock phase =>
    exact ⟨before.moveFeeder (by simp [phase]) (by simp) (by simp) (by simp [Feeder.Owns]), rfl⟩
  | acquireFeed phase free =>
    exact ⟨before.moveFeeder (by simp [phase]) (by simp) (by simp) (fun _ => free.2), rfl⟩
  | feed _ ran clear =>
    have actual := checked.actual (call := .feed) permitted before.fits True.intro ran
    exact ⟨⟨actual.fits, by simp [Feeder.Owns], fun main => ⟨by simp, (before.activated main).2⟩,
      iff_of_false (by simp) clear, before.initialized⟩, rfl, actual⟩
  | retain held ran due =>
    have actual := checked.actual (call := .feed) permitted before.fits True.intro ran
    exact ⟨⟨actual.fits, fun _ => before.exclusive (.inl held),
      fun main => ⟨by simp, (before.activated main).2⟩,
      iff_of_true rfl due, before.initialized⟩, rfl, actual⟩
  | service _ _ ran outputs =>
    have actual := checked.actual (call := .take) permitted before.fits True.intro ran
    exact ⟨⟨actual.fits, by simp [Worker.Owns], by simp [State.Active], by simp [State.Due],
      checked.delivered actual outputs⟩, rfl, actual⟩
  | activateWorker phase | submitTake phase =>
    exact ⟨before.privateStep (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) True.intro, rfl⟩
  | acquireTake phase free =>
    exact ⟨before.moveWorker (by simp [phase]) (by simp) (fun lock => (free.1 lock).elim)
      (by simp) before.fits True.intro, rfl⟩
  | enqueue phase closed =>
    exact ⟨before.moveWorker (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (fun due => closed due.2) before.fits True.intro, rfl⟩
  | take phase _ ran outputs =>
    have actual := checked.actual (call := .take) permitted before.fits True.intro ran
    exact ⟨before.moveWorker (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) actual.fits (checked.delivered actual outputs), rfl, actual⟩
  | resume phase =>
    have initialized := before.atWorker phase
    exact ⟨before.privateStep (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) initialized, rfl⟩
  | copyBack phase wrote =>
    have fit := before.atWorker phase
    cases Option.some.inj (wrote.symm.trans (copy_checked s.locals fit))
    exact ⟨before.privateStep (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) ⟨fit, rfl⟩, rfl⟩
  | compute phase ran =>
    obtain ⟨fit, copied⟩ := before.atWorker phase
    rw [copied] at ran
    exact ⟨before.privateStep (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) ⟨fit, copied, ran, (checked.evaluated fit ran).1⟩, rfl⟩
  | assign phase wrote =>
    obtain ⟨fit, copied, ran, result⟩ := before.atWorker phase
    cases Option.some.inj (wrote.symm.trans (assign_checked s.locals result))
    exact ⟨before.privateStep (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) ⟨fit, copied, ran, result, rfl⟩, rfl⟩
  | submitPublish phase =>
    have initialized := before.atWorker phase
    have assigned := initialized.2.2.2.2
    refine ⟨before.privateStep (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) ?_, rfl⟩
    rw [assigned]
    exact initialized
  | acquirePublish phase free =>
    have initialized := before.atWorker phase
    exact ⟨before.moveWorker (by simp [phase]) (by simp) (fun lock => (free.1 lock).elim)
      (by simp) before.fits initialized, rfl⟩
  | @publish x y result phase ran =>
    obtain ⟨_, _, _, fit, _⟩ := before.atWorker phase
    have actual := checked.actual (call := .publish y) permitted before.fits fit ran
    exact ⟨before.moveWorker (by simp [phase]) (by simp) (by simp [Worker.Owns])
      (by simp) actual.fits True.intro, rfl, actual⟩

/-- The set of waiting entry callers in declaration order. A task waiting
for the mutex has no entry record on the queue. -/
def State.queue (s : State) (p : Program) : List (Fin 2) :=
  (List.finRange 2).filter fun i =>
    decide (p.resolve (.worker i) = .worker ∧ s.worker = .queued)

theorem State.queue_eq (s : State) (p : Program) :
    s.queue p = if s.worker = .queued then [p.worker] else [] := by
  have indices : List.finRange 2 = [0, 1] := rfl
  cases order : p.workerFirst <;> by_cases waiting : s.worker = .queued <;>
    simp [State.queue, indices, Program.resolve, Program.worker, order, waiting]

theorem State.queue_bound (s : State) (p : Program) : (s.queue p).length ≤ 1 := by
  rw [s.queue_eq]
  split <;> simp

theorem Safe.free_closed (safe : Safe p s) (free : s.Free) (waiting : s.worker = .queued) :
    ¬p.Open s.store :=
  fun openNow => free.1 (.inr (.inl (safe.service.mpr ⟨waiting, openNow⟩)))

theorem Step.enqueue_closed (step : Step p world s .worker event t)
    (before : Safe p s) (held : s.worker = .holding) (closed : ¬p.Open s.store) :
    s.queue p = [] ∧ t.queue p = [p.worker] ∧ t.Free ∧ t.store = s.store ∧
      t.locals = s.locals ∧ event = none := by
  cases step with
  | enqueue =>
    have released : ¬s.feeder.Owns :=
      fun lock => before.exclusive lock (by simp [held, Worker.Owns])
    exact ⟨by simp [State.queue_eq, held], by simp [State.queue_eq], ⟨released, by simp [Worker.Owns]⟩,
      rfl, rfl, rfl⟩
  | take _ opened => exact (closed opened).elim
  | activateWorker start | submitTake start | waitTake start | acquireTake start | blocked start
  | resume start | copyBack start | compute start | assign start | submitPublish start
  | waitPublish start | acquirePublish start | publish start => simp [held] at start

theorem Step.queued (step : Step p world s .worker event t) (waiting : s.worker = .queued) :
    t = s ∧ event = none := by
  cases step with
  | blocked => exact ⟨rfl, rfl⟩
  | activateWorker start | submitTake start | waitTake start | acquireTake start
  | enqueue start | take start | resume start | copyBack start | compute start | assign start
  | submitPublish start | waitPublish start | acquirePublish start | publish start =>
    simp [waiting] at start

theorem Step.opens (step : Step p world s .feeder event t) (held : s.feeder = .holding)
    (waiting : s.worker = .queued) (opened : p.Open t.store) :
    t.feeder = .servicing ∧ t.worker = .queued ∧ ¬t.Free ∧
      ∃ result, event = some ⟨.feed, result⟩ ∧ t.store = result.store := by
  cases step with
  | retain => exact ⟨rfl, waiting, fun free => free.1 (.inr (.inl rfl)), _, rfl, rfl⟩
  | feed _ _ clear => exact (clear ⟨waiting, opened⟩).elim
  | activateFeeder start | submitFeed start | waitFeed start | acquireFeed start
  | service start | unlock start => simp [held] at start

/-- A peer's service installs the entry result under its retained lock.
The logical caller still owns both locals, with their previous contents.
No new acquisition or intervening store is possible. -/
theorem Step.mandatory (step : Step p world s .feeder event t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s)
    (held : s.feeder = .servicing) :
    s.queue p = [p.worker] ∧ p.Open s.store ∧ t.queue p = [] ∧ t.locals = s.locals ∧
    t.feeder = .releasing ∧ ¬t.Free ∧ ∃ result x,
      event = some ⟨.take, result⟩ ∧ result.returned.outputs = [.integer x] ∧
      t.worker = .completed x ∧ t.store = result.store ∧
      ActionAt p.schema world p.operations s.store Call.take.request result := by
  cases step with
  | service _ due ran outputs =>
    exact ⟨by simp [State.queue_eq, due.1], due.2, by simp [State.queue_eq], rfl, rfl,
      fun free => free.1 (.inr (.inr rfl)), _, _, rfl, outputs, rfl, rfl,
      checked.actual (call := .take) permitted before.fits True.intro ran⟩
  | activateFeeder start | submitFeed start | waitFeed start | acquireFeed start
  | feed start | retain start | unlock start => simp [held] at start

end Silver.Packages.ProtectedObjects.ScalarWorkers
