module

public import Silver.PeriodicSafety

@[expose] public section
noncomputable section

/-! Queue and lock consequences of the timed schedule. The procedure
and entry can run in either declaration order. During service the
physical lock owner and the caller recorded in the history differ. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open ScalarProcedures (World)

variable {n : Nat} {w : Worker n} {p : Program n} {world : World}
  {s t : State n} {now : Time} {e : Event n} {i : Fin n}
  {choices : List (Pick n)} {events : List (Event n)}

/-- A timed submission can encounter an occupied lock, even though the
producer itself owned no lock during the preceding absolute delay. -/
theorem Step.contended (step : Step w p world s (.worker w.owner now) e t)
    (pending : s.core.phase w.owner = .waiting) (busy : ¬s.core.Free) :
    e = .contend ∧ t = s := by
  cases step with
  | peer other => exact (other rfl).elim
  | contend => exact ⟨rfl, rfl⟩
  | acquire _ free => exact (busy free).elim
  | start phase | arm phase | exhausted phase | wait phase | submit phase
  | release phase | retain phase | service phase => simp [pending] at phase

/-- A queued call sees the producer's updated frame before any unlock.
The procedure has run, and the timed call remains outstanding. -/
theorem Step.opens_waiter (step : Step w p world s (.worker w.owner now) e t)
    (checked : p.Checked) (before : Invariant w p s)
    (held : s.core.phase w.owner = .holding) (queued : s.core.phase i = .queued)
    (opened : p.Open i t.core.store) :
    ∃ deadline result, e = .retain deadline result ∧ t.core.store = result.store ∧
      t.core.phase w.owner = .servicing ∧ t.core.phase i = .queued ∧ ¬t.core.Free ∧
      t.inFlight w = [deadline] := by
  cases step with
  | peer other => exact (other rfl).elim
  | start phase | arm phase | exhausted phase | wait phase | submit phase
  | contend phase | acquire phase | service phase => simp [held] at phase
  | release _ _ action =>
    obtain ⟨_, _, _, servicing, _⟩ := action.opens_waiter checked before.core held queued opened
    simp [StaticTasks.State.update] at servicing
  | retain _ _ action =>
    obtain ⟨_, _, _, servicing, waiting, busy⟩ :=
      action.opens_waiter checked before.core held queued opened
    exact ⟨_, _, rfl, rfl, servicing, waiting, busy,
      by simp [State.inFlight, State.pending, StaticTasks.State.update, Register.reached]⟩

/-- The next selection of the lock owner must service exactly this
consumer. Both return, with no second submission or intervening lock. -/
theorem Step.mandatory (step : Step w p world s (.worker w.owner now) e t)
    (checked : p.Checked) (permitted : world.Fits) (before : Invariant w p s)
    (held : s.core.phase w.owner = .servicing) (queued : s.core.phase i = .queued) :
    ∃ deadline result, e = .service deadline i result ∧ e.visit w = some ⟨i, result⟩ ∧
      s.reg = .current deadline ∧ t.reg = .current deadline ∧ p.Open i s.core.store ∧
      ActionAt p.schema world p.operations s.core.store (p.request i) result ∧
      t.core.store = result.store ∧ t.core.phase w.owner = .ready ∧ t.core.phase i = .ready ∧
      t.core.Free ∧ t.core.queue = [] := by
  cases step with
  | peer other => exact (other rfl).elim
  | start phase | arm phase | exhausted phase | wait phase | submit phase
  | contend phase | acquire phase | release phase | retain phase => simp [held] at phase
  | @service _ deadline j result _ called waiting action =>
    have same := before.core.queue_unique checked waiting queued
    subst j
    obtain ⟨received, visit, done⟩ := action.mandatory checked permitted before.core held queued
    have equal : received = result := by cases visit; rfl
    subst received
    exact ⟨deadline, result, rfl, rfl, called, rfl, done⟩

theorem Prefix.paused (trace : Prefix w p world s choices events t)
    (paused : ∀ now, Pick.worker w.owner now ∉ choices) :
    Choice.worker w.owner ∉ events.filterMap (Event.selection w) := by
  induction trace with
  | empty => simp
  | @next s pick e t rest events final step _ ih =>
    have tail := ih (fun now member => paused now (List.mem_cons_of_mem _ member))
    have other : ∀ time, pick ≠ .worker w.owner time :=
      fun time same => paused time (by rw [same]; simp)
    cases step with
    | peer different => simp [Event.selection, Ne.symm different, tail]
    | environment => simp [Event.selection, tail]
    | _ => exact (other _ rfl).elim

/-- Switching away during service preserves the exact poststore and
the queue for any number of scheduling choices. -/
theorem Prefix.pending_service (trace : Prefix w p world s choices events t)
    (checked : p.Checked) (permitted : world.Fits) (before : Invariant w p s)
    (held : s.core.phase w.owner = .servicing) (queued : s.core.phase i = .queued)
    (paused : ∀ now, Pick.worker w.owner now ∉ choices) :
    t.core.phase w.owner = .servicing ∧ t.core.phase i = .queued ∧
      t.core.store = s.core.store ∧ events.filterMap (Event.visit w) = [] :=
  trace.erase.pending_service checked permitted before.core held queued (trace.paused paused)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {r : OriginalPrefix ctx sources}
  (a : Reading r n)

/-- The entry caller can activate, queue, acquire or run its body
independently. In particular the producer can be dormant, delaying or
permanently exhausted. Only a queued peer remains blocked in those phases. -/
theorem Reading.peer_progress (permitted : world.Fits) (before : Invariant a.worker a.program s)
    (other : i ≠ a.worker.owner) (unqueued : s.core.phase i ≠ .queued)
    (outside : ¬(s.core.phase a.worker.owner).Owns) (now : Time) :
    ∃ visit u, Step a.worker a.program world s (.worker i now) (.peer i visit) ⟨u, s.reg⟩ ∧
      u ≠ s.core ∧ u.phase a.worker.owner = s.core.phase a.worker.owner := by
  obtain ⟨visit, u, action⟩ := a.base.safe.checked.step permitted before.core (.worker i)
  have enabled : s.core.Enabled (.worker i) := by
    refine ⟨unqueued, ?_⟩
    by_cases pending : s.core.phase i = .waiting
    · right
      intro j
      by_cases self : j = a.worker.owner
      · exact self ▸ outside
      · have same := a.base.safe.checked.unique _ _ (a.peer self).2 (a.peer other).2
        simp [same, pending, Phase.Owns]
    · exact .inl pending
  have owner := ((action.control a.worker.owner).1 (by simpa using other)).resolve_right
    (fun waiting => a.ordinary (before.core.queued _ waiting.1))
  exact ⟨visit, u, .peer other action, action.progress enabled, owner⟩

/-- A false barrier releases the lock and queues the only caller
without an action or an update. -/
theorem Reading.closed_call (step : Step a.worker a.program world s (.worker i now) e t)
    (permitted : world.Fits) (before : Invariant a.worker a.program s)
    (other : i ≠ a.worker.owner) (held : s.core.phase i = .holding)
    (closed : ¬a.program.Open i s.core.store) :
    s.core.queue = [] ∧ t.core.queue = [i] ∧ t.core.Free ∧ t.core.store = s.core.store ∧
      e.visit a.worker = none ∧ t.reg = s.reg := by
  cases step with
  | peer _ action =>
    obtain ⟨empty, queued, free, same, none⟩ :=
      action.closed_call a.base.safe.checked permitted before.core held closed
    exact ⟨empty, queued, free, same, none, rfl⟩
  | _ => exact (other rfl).elim

/-- Once the producer is exhausted and the consumer is queued, every
continuation preserves both the outstanding call and the object. -/
theorem Reading.permanent_queue (trace : Prefix a.worker a.program world s choices events t)
    {next : Time} (ready : s.core.phase a.worker.owner = .ready) (head : s.reg = .current next)
    (full : advance next a.period.span = some .exhausted)
    (other : i ≠ a.worker.owner) (waiting : s.core.phase i = .queued) :
    t.core.phase i = .queued ∧ t.core.store = s.core.store ∧
      events.filterMap (Event.visit a.worker) = [] := by
  have blocked (j : Fin n) (peer : j ≠ a.worker.owner) : s.core.phase j = .queued := by
    rw [a.base.safe.checked.unique _ _ (a.peer peer).2 (a.peer other).2]
    exact waiting
  obtain ⟨phases, rest⟩ := trace.stalled ready head full blocked
  exact ⟨by rw [phases]; exact waiting, rest⟩

/-- The consumer can reach a closed barrier before the producer has
even sampled Clock. The two roles use worker indices from the source. -/
def queuedPicks (w : Worker n) (i : Fin n) (origin : Time) : List (Pick n) :=
  [.worker i origin, .worker i origin, .worker i origin, .worker i origin,
   .worker w.owner origin]

def queuedEvents (i : Fin n) (origin : Time) : List (Event n) :=
  [.peer i none, .peer i none, .peer i none, .peer i none, .clock origin]

theorem Reading.initial_queue (other : i ≠ a.worker.owner)
    (closed : ¬a.program.Open i a.program.initial.store) (origin : Time) :
    ∃ s, Prefix a.worker a.program world (initial a.program)
      (queuedPicks a.worker i origin) (queuedEvents i origin) s ∧
      s.core.phase i = .queued ∧ s.core.phase a.worker.owner = .ready ∧
      s.core.Free ∧ s.reg = .current origin ∧ s.core.store = a.program.initial.store := by
  let ready := a.program.initial.update i .ready a.program.initial.store
  let pending := ready.update i .waiting ready.store
  let held := pending.update i .holding pending.store
  let waiting := held.update i .queued held.store
  let started := waiting.update a.worker.owner .ready waiting.store
  have free : pending.Free := by
    intro k
    by_cases same : k = i <;>
      simp [pending, ready, StaticTasks.State.update, same, Program.initial, Phase.Owns]
  have dormant : waiting.phase a.worker.owner = .dormant := by
    simp [waiting, held, pending, ready, StaticTasks.State.update, Ne.symm other, Program.initial]
  refine ⟨⟨started, .current origin⟩, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · exact .next (.peer other (.activate rfl))
      (.next (.peer other (.submit (by simp [StaticTasks.State.update])))
        (.next (.peer other (.acquire (by simp [StaticTasks.State.update]) free))
          (.next (.peer other (.enqueue (by simp [StaticTasks.State.update]) closed))
            (.next (.start dormant) (.empty _)))))
  · simp [started, waiting, StaticTasks.State.update, other]
  · simp [started, StaticTasks.State.update]
  · intro k
    by_cases owner : k = a.worker.owner
    · simp [started, StaticTasks.State.update, Phase.Owns, owner]
    · by_cases same : k = i <;>
        simp [started, waiting, held, pending, ready, StaticTasks.State.update, other,
          owner, same, Program.initial, Phase.Owns]

theorem Prefix.append {u : State n} {more : List (Pick n)} {later : List (Event n)}
    (first : Prefix w p world s choices events t) (rest : Prefix w p world t more later u) :
    Prefix w p world s (choices ++ more) (events ++ later) u := by
  induction first with
  | empty => exact rest
  | next step _ ih => exact .next step (ih rest)

/-- A guarded deadline can open the waiting entry. Both bodies run
in one acquisition, with each visit attributed to its own caller. -/
theorem Reading.signal (permitted : world.Fits) (other : i ≠ a.worker.owner)
    (closed : ¬a.program.Open i a.program.initial.store)
    {origin deadline observed : Time} (armed : advance origin a.period.span = some (.arm deadline))
    (due : deadline.ticks ≤ observed.ticks) {sent : Observation}
    (signal : ActionAt a.program.schema world a.program.operations a.program.initial.store
      (a.program.request a.worker.owner) sent) (opened : a.program.Open i sent.store) :
    ∃ received t, Prefix a.worker a.program world (initial a.program)
      (queuedPicks a.worker i origin ++ [.worker a.worker.owner origin,
        .worker a.worker.owner observed, .worker a.worker.owner observed,
        .worker a.worker.owner observed, .worker a.worker.owner observed])
      (queuedEvents i origin ++ [.arm origin deadline, .submit deadline observed, .acquire,
        .retain deadline sent, .service deadline i received]) t ∧
      ActionAt a.program.schema world a.program.operations sent.store (a.program.request i) received ∧
      t.core.store = received.store ∧ t.core.phase a.worker.owner = .ready ∧
      t.core.phase i = .ready ∧ t.core.Free ∧ t.core.queue = [] := by
  obtain ⟨s, start, waiting, ready, unlocked, head, frame⟩ :=
    a.initial_queue (world := world) other closed origin
  let pending := s.core.update a.worker.owner .waiting s.core.store
  let held := pending.update a.worker.owner .holding pending.store
  let retained := held.update a.worker.owner .servicing sent.store
  have free : pending.Free := by
    intro k
    by_cases same : k = a.worker.owner
    · simp [pending, StaticTasks.State.update, Phase.Owns, same]
    · simpa [pending, StaticTasks.State.update, same] using unlocked k
  have owner : held.phase a.worker.owner = .holding := by simp [held, StaticTasks.State.update]
  have queued : held.phase i = .queued := by
    simp [held, pending, StaticTasks.State.update, other, waiting]
  obtain ⟨_, found, _, ran, _⟩ := signal.performed
  rw [← frame] at ran
  have retain : StaticTasks.Step a.program world held (.worker a.worker.owner)
      (some ⟨a.worker.owner, sent⟩) retained :=
    .retain owner (fun b present target => (a.ordinary ⟨b, present, target⟩).elim)
      found ran ⟨i, queued, opened⟩
  have first : Prefix a.worker a.program world s [.worker a.worker.owner origin,
      .worker a.worker.owner observed, .worker a.worker.owner observed, .worker a.worker.owner observed]
      [.arm origin deadline, .submit deadline observed, .acquire, .retain deadline sent]
      ⟨retained, .current deadline⟩ :=
    .next (.arm ready head armed) (.next (.submit ready rfl due)
      (.next (.acquire (by simp [StaticTasks.State.update]) free)
        (.next (.retain owner rfl retain) (.empty _))))
  have checked := a.base.safe.checked
  have before := (start.append first).safe checked permitted (initial_safe a.worker checked)
  obtain ⟨e, t, step⟩ := exists_step checked a.ordinary permitted before (.worker a.worker.owner observed)
  obtain ⟨d, result, event, _, same, _, _, action, rest⟩ := step.mandatory checked permitted before
    (i := i) (by simp [retained, StaticTasks.State.update])
    (by simp [retained, StaticTasks.State.update, other, queued])
  have eq : deadline = d := Register.current.inj same
  subst d e
  exact ⟨result, t, start.append (first.append (.next step (.empty _))), action, rest⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
