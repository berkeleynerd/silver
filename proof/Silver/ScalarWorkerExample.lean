module

public import Silver.ScalarWorkerExampleProgram

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Example
open ScalarFunctions (Frame)
open ScalarProcedures (World Return)

private theorem silent {p : Program} {s t final : State} {pick schedule visits}
    (step : Step p .static s pick none t) (rest : Prefix p .static t schedule visits final) :
    Prefix p .static s (pick :: schedule) visits final := .next step rest

private theorem observed {p : Program} {s t final : State} {pick visit schedule visits}
    (step : Step p .static s pick (some visit) t) (rest : Prefix p .static t schedule visits final) :
    Prefix p .static s (pick :: schedule) (visit :: visits) final := .next step rest

def start : Frame := initialState schema
def first : Observation := ⟨offer start, Return.empty⟩
def taken : Observation := ⟨receive first.store, ⟨[.integer 101], []⟩⟩
def second : Observation := ⟨offer taken.store, Return.empty⟩
def claimed : Observation := ⟨claim second.store [.integer 1], Return.empty⟩

private theorem dispatch (order : Bool) (frame : Frame) (fits : schema.Fits frame)
    (call : Call) (typed : call.Typed) (result : Observation)
    (source : ∀ body, lookupRoutine (program order).operations call.request.identity = some body →
      body.run .static frame call.request.arguments = some (result.store, result.returned)) :
    (program order).Dispatch .static frame call result := by
  obtain ⟨obs, action⟩ := (checked order).action World.static_fits fits typed
  obtain ⟨body, found, ran, invoked, _⟩ := action.performed
  exact ⟨body, found, invoked.trans (ran.symm.trans (source body found))⟩

private theorem first_call (order : Bool) : (program order).Dispatch .static start .feed first := by
  refine dispatch order start (checked order).initial.fits .feed True.intro first ?_
  intro body found
  cases Option.some.inj found
  rfl

private theorem take_call (order : Bool) :
    (program order).Dispatch .static first.store .take taken := by
  have fit := ((checked order).actual (call := .feed) World.static_fits
    (checked order).initial.fits True.intro (first_call order)).fits
  refine dispatch order first.store fit .take True.intro taken ?_
  intro body found
  cases Option.some.inj found
  rfl

private theorem second_call (order : Bool) :
    (program order).Dispatch .static taken.store .feed second := by
  have one := ((checked order).actual (call := .feed) World.static_fits
    (checked order).initial.fits True.intro (first_call order)).fits
  have two := ((checked order).actual (call := .take) World.static_fits one True.intro (take_call order)).fits
  refine dispatch order taken.store two .feed True.intro second ?_
  intro body found
  cases Option.some.inj found
  rfl

private theorem claim_call (order : Bool) :
    (program order).Dispatch .static second.store (.publish 1) claimed := by
  have one := ((checked order).actual (call := .feed) World.static_fits
    (checked order).initial.fits True.intro (first_call order)).fits
  have two := ((checked order).actual (call := .take) World.static_fits one True.intro (take_call order)).fits
  have three := ((checked order).actual (call := .feed) World.static_fits two True.intro (second_call order)).fits
  refine dispatch order second.store three (.publish 1) (show Integer.InRange 1 from by decide) claimed ?_
  intro body found
  cases Option.some.inj found
  rfl

def emptyLocals := (program false).initial.locals
def received (queued : Bool) : State :=
  ⟨if queued then .releasing else .ready, .completed 101, emptyLocals, false, taken.store⟩

def delivery (queued : Bool) : List Choice :=
  if queued then [.worker, .worker, .worker, .worker, .feeder, .feeder, .feeder, .feeder, .feeder]
  else [.feeder, .feeder, .feeder, .feeder, .worker, .worker, .worker, .worker]

/-- Either task may run before the other activates. Immediate service has
already released the object. Queued service has just notified the caller. -/
theorem delivery_run (order queued : Bool) :
    Prefix (program order) .static (program order).initial (delivery queued)
      [⟨.feed, first⟩, ⟨.take, taken⟩] (received queued) := by
  cases queued with
  | false =>
    refine silent (.activateFeeder rfl) ?_
    refine silent (.submitFeed rfl) ?_
    refine silent (.acquireFeed rfl ⟨by simp [Feeder.Owns], by simp [Worker.Owns, Program.initial,
      Program.initialWith]⟩) ?_
    refine observed (.feed rfl (first_call order) (by simp [State.Due, Program.initial,
      Program.initialWith])) ?_
    refine silent (.activateWorker rfl) ?_
    refine silent (.submitTake rfl) ?_
    refine silent (.acquireTake rfl ⟨by simp [Feeder.Owns], by simp [Worker.Owns]⟩) ?_
    exact observed (.take rfl rfl (take_call order) rfl) (.empty _)
  | true =>
    refine silent (.activateWorker rfl) ?_
    refine silent (.submitTake rfl) ?_
    refine silent (.acquireTake rfl ⟨by simp [Feeder.Owns, Program.initial, Program.initialWith],
      by simp [Worker.Owns]⟩) ?_
    refine silent (.enqueue rfl (by change ¬false = true; decide)) ?_
    refine silent (.activateFeeder rfl) ?_
    refine silent (.submitFeed rfl) ?_
    refine silent (.acquireFeed rfl ⟨by simp [Feeder.Owns], by simp [Worker.Owns]⟩) ?_
    refine observed (.retain rfl (first_call order) ⟨rfl, rfl⟩) ?_
    exact observed (.service rfl ⟨rfl, rfl⟩ (take_call order) rfl) (.empty _)

def paused : State := ⟨.ready, .completed 101, emptyLocals, false, second.store⟩

def interfere (queued : Bool) : List Choice :=
  (if queued then [.feeder] else []) ++ [.feeder, .feeder, .feeder]

private theorem offer_again (order queued : Bool) :
    Prefix (program order) .static (received queued) (interfere queued) [⟨.feed, second⟩] paused := by
  have again : Prefix (program order) .static (received false) [.feeder, .feeder, .feeder]
      [⟨.feed, second⟩] paused := by
    refine silent (.submitFeed rfl) ?_
    refine silent (.acquireFeed rfl ⟨by simp [Feeder.Owns], by simp [Worker.Owns, received]⟩) ?_
    exact observed (.feed rfl (second_call order) (by simp [State.Due, received])) (.empty _)
  cases queued with
  | false => exact again
  | true => exact silent (.unlock rfl) again

def copied := requestTarget.write (.integer 101) emptyLocals
def assigned := candidateTarget.write (.integer 1) copied
def final : State := ⟨.ready, .ready, assigned, false, claimed.store⟩

def finish : List Choice := [.worker, .worker, .worker, .worker, .worker, .worker, .worker]

private theorem finish_run (order : Bool) :
    Prefix (program order) .static paused finish [⟨.publish 1, claimed⟩] final := by
  refine silent (.resume rfl) ?_
  refine silent (.copyBack rfl (copy_checked _ (show Integer.InRange 101 from by decide))) ?_
  refine silent (.compute rfl (decode101 order)) ?_
  refine silent (.assign rfl (assign_checked _ (show Integer.InRange 1 from by decide))) ?_
  refine silent (.submitPublish rfl) ?_
  refine silent (.acquirePublish rfl ⟨by simp [Feeder.Owns, paused], by simp [Worker.Owns]⟩) ?_
  exact observed (.publish rfl (claim_call order)) (.empty _)

/-- Both declaration orders and both paths. The intervening offer has
already installed 102 before the caller resumes. The worker still reads
101, publishes 1 and leaves pending 102 intact under the new lock. -/
theorem interference (order queued : Bool) :
    Prefix (program order) .static (program order).initial
      (delivery queued ++ interfere queued ++ finish)
      [⟨.feed, first⟩, ⟨.take, taken⟩, ⟨.feed, second⟩, ⟨.publish 1, claimed⟩] final ∧
    first.store.integers 2 = 101 ∧ taken.returned.outputs = [.integer 101] ∧
    taken.store.booleans 1 = false ∧ paused.worker = .completed 101 ∧
    paused.store.integers 2 = 102 ∧ paused.store.booleans 1 = true ∧
    final.locals.integers 1 = 101 ∧ final.locals.integers 2 = 1 ∧
    final.store.integers 3 = 1 ∧ final.store.integers 2 = 102 ∧ final.store.booleans 1 = true :=
  ⟨((delivery_run order queued).append (offer_again order queued)).append (finish_run order),
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Notification need not wait for the feeder to unlock. Private work can
finish, but a publication attempt must still wait for a new acquisition. -/
theorem early_resume (order : Bool) :
    let waiting : State := ⟨.releasing, .calling 101 1, assigned, false, taken.store⟩
    Prefix (program order) .static (received true)
      [.worker, .worker, .worker, .worker, .worker, .worker] [] waiting ∧
    ¬waiting.Free ∧
    Step (program order) .static waiting .feeder none {waiting with feeder := .ready} ∧
    Step (program order) .static {waiting with feeder := .ready} .worker none
      {waiting with feeder := .ready, worker := .publishing 101 1} := by
  dsimp only
  refine ⟨?_, fun free => free.1 (.inr (.inr rfl)), .unlock rfl,
    .acquirePublish rfl ⟨by simp [Feeder.Owns], by simp [Worker.Owns]⟩⟩
  refine silent (.resume rfl) ?_
  refine silent (.copyBack rfl (copy_checked _ (show Integer.InRange 101 from by decide))) ?_
  refine silent (.compute rfl (decode101 order)) ?_
  refine silent (.assign rfl (assign_checked _ (show Integer.InRange 1 from by decide))) ?_
  refine silent (.submitPublish rfl) ?_
  exact silent (.waitPublish rfl (fun free => free.1 (.inr (.inr rfl)))) (.empty _)

end Silver.Packages.ProtectedObjects.ScalarWorkers.Example
