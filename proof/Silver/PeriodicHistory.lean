module

public import Silver.PeriodicPrefix

@[expose] public section

/-! Observable finite schedules. A pending expiration, a delayed lock
acquisition and a worker at the exhausted loop head are distinct states. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarProcedures (World)

variable {n : Nat}

inductive Prefix (w : Worker n) (p : Program n) (world : World) :
    State n → List (Pick n) → List (Event n) → State n → Prop
  | empty (s) : Prefix w p world s [] [] s
  | next {s pick event t rest events final}
      (step : Step w p world s pick event t)
      (tail : Prefix w p world t rest events final) :
      Prefix w p world s (pick :: rest) (event :: events) final

variable {w : Worker n} {p : Program n} {world : World}
  {s t : State n} {pick : Pick n} {event : Event n}
  {choices : List (Pick n)} {events : List (Event n)}

theorem run (checked : p.Checked) (ordinary : ¬p.Entry w.owner)
    (permitted : world.Fits) (before : Invariant w p s) (schedule : List (Pick n)) :
    ∃ events final, Prefix w p world s schedule events final := by
  induction schedule generalizing s with
  | nil => exact ⟨_, _, .empty s⟩
  | cons choice rest ih =>
    obtain ⟨_, _, step⟩ := exists_step checked ordinary permitted before choice
    obtain ⟨_, _, tail⟩ := ih (step.safe checked permitted before)
    exact ⟨_, _, .next step tail⟩

theorem Prefix.safe (trace : Prefix w p world s choices events t)
    (checked : p.Checked) (permitted : world.Fits) (before : Invariant w p s) :
    Invariant w p t := by
  induction trace with
  | empty => exact before
  | next step _ ih => exact ih (step.safe checked permitted before)

/-- All and only the protected dispatches survive erasure. The projected
worker's progress theorem need not hold at a timed state. -/
theorem Prefix.erase (trace : Prefix w p world s choices events t) :
    StaticTasks.Prefix p world s.core (events.filterMap (Event.selection w))
      (events.filterMap (Event.visit w)) t.core := by
  induction trace with
  | empty => exact .empty _
  | @next s pick event t rest events final step tail ih =>
    have projected := step.erase
    cases selected : event.selection w with
    | none =>
      rw [selected] at projected
      rw [projected.1] at ih
      simpa only [List.filterMap_cons, selected, projected.2] using ih
    | some choice =>
      rw [selected] at projected
      have more := StaticTasks.Prefix.next projected ih
      cases call : event.visit w <;>
        simpa only [List.filterMap_cons, selected, call, Option.toList, List.cons_append,
          List.nil_append] using more

def Event.sample : Event n → Option Time
  | .clock now => some now
  | _ => none

def Event.submitted : Event n → Option Time
  | .submit deadline _ => some deadline
  | _ => none

/-- Count the producer body at dispatch and its return after any
required service. Both views use the original submitted deadline. -/
def Event.accounted (returned : Bool) : Event n → Option Time
  | .release deadline _ => some deadline
  | .retain deadline _ => if returned then none else some deadline
  | .service deadline _ _ => if returned then some deadline else none
  | _ => none

abbrev Event.completed (e : Event n) := e.accounted true
abbrev Event.dispatched (e : Event n) := e.accounted false

def Register.reached : Register → Option Time
  | .fresh => none
  | .current next | .delaying next _ => some next

def State.pending (w : Worker n) (returned : Bool) (s : State n) : List Time :=
  if s.core.phase w.owner = .waiting ∨ s.core.phase w.owner = .holding ∨
      returned = true ∧ s.core.phase w.owner = .servicing
  then s.reg.reached.toList else []

abbrev State.inFlight (w : Worker n) (s : State n) := s.pending w true

theorem Step.balance (step : Step w p world s pick event t) (returned : Bool) :
    s.pending w returned ++ event.submitted.toList =
      (event.accounted returned).toList ++ t.pending w returned := by
  cases step with
  | environment action => cases action <;> simp [State.pending, Event.submitted, Event.accounted]
  | peer other action =>
    rcases (action.control w.owner).1 (by simpa using other) with same | ⟨queued, woke⟩
    · simp [State.pending, Event.submitted, Event.accounted, same]
    · simp [State.pending, Event.submitted, Event.accounted, queued, woke]
  | start phase | arm phase | wait phase | exhausted phase | submit phase
  | contend phase | acquire phase =>
    simp [State.pending, Event.submitted, Event.accounted, phase, StaticTasks.State.update, Register.reached]
  | release phase called | retain phase called | service phase called =>
    cases returned <;>
      simp [State.pending, Event.submitted, Event.accounted, phase, called, StaticTasks.State.update,
        Register.reached]

private theorem filter_cons {α : Type} (f : Event n → Option α) (e : Event n) (es : List (Event n)) :
    (e :: es).filterMap f = (f e).toList ++ es.filterMap f := by
  cases value : f e <;> simp [value]

/-- A delay without a submission creates no action. During retained
service the procedure body has run, and its call is still outstanding. -/
theorem Prefix.balance (trace : Prefix w p world s choices events t) (returned : Bool) :
    s.pending w returned ++ events.filterMap Event.submitted =
      events.filterMap (Event.accounted returned) ++ t.pending w returned := by
  induction trace with
  | empty => simp
  | next step _ ih =>
    rw [filter_cons, filter_cons, ← List.append_assoc, step.balance, List.append_assoc,
      ih, List.append_assoc]

def Period.releases (period : Period) (origin : Time) : List Time → Prop
  | [] => True
  | deadline :: rest =>
    deadline.ticks = origin.ticks + period.span.ticks ∧ deadline.ticks ≤ horizon ∧
      period.releases deadline rest

/-- The unique activation sample anchors the whole schedule. A late
expiration leaves the next release anchored to the preceding target. -/
def Period.schedule (period : Period) (origins deadlines : List Time) : Prop :=
  match origins with
  | [] => deadlines = []
  | [origin] => period.releases origin deadlines
  | _ => False

private theorem Step.schedule (step : Step w p world s pick event t)
    (before : Invariant w p s)
    (later : w.period.schedule (t.reg.reached.toList ++ events.filterMap Event.sample)
      (events.filterMap Event.submitted)) :
    w.period.schedule (s.reg.reached.toList ++ (event :: events).filterMap Event.sample)
      ((event :: events).filterMap Event.submitted) := by
  have valid := before.control
  cases step with
  | environment | peer | contend | acquire => exact later
  | start phase =>
    cases registered : s.reg <;> simp [registered, phase] at valid
    exact later
  | arm _ head =>
    rw [head]
    exact later
  | exhausted | wait => exact later
  | @submit now prior deadline _ pending due =>
    rw [pending] at valid ⊢
    obtain ⟨value, fits⟩ := (w.period.arm_iff ..).mp valid.2
    change w.period.schedule (deadline :: events.filterMap Event.sample)
      (events.filterMap Event.submitted) at later
    change w.period.schedule (prior :: events.filterMap Event.sample)
      (deadline :: events.filterMap Event.submitted)
    cases samples : events.filterMap Event.sample with
    | nil => rw [samples] at later; exact ⟨value, fits, later⟩
    | cons => rw [samples] at later; exact False.elim later
  | release _ called | retain _ called | service _ called =>
    rw [called]
    exact later

theorem Prefix.schedule (trace : Prefix w p world s choices events t)
    (checked : p.Checked) (permitted : world.Fits) (before : Invariant w p s) :
    w.period.schedule (s.reg.reached.toList ++ events.filterMap Event.sample)
      (events.filterMap Event.submitted) := by
  induction trace with
  | empty s => cases s.reg <;> simp [Register.reached, Period.schedule, Period.releases]
  | next step _ ih => exact step.schedule before (ih (step.safe checked permitted before))

/-- The time accumulated by the prefix is only a proof witness. No
unobserved time advance is needed for arithmetic or prefix safety. -/
def Register.before (r : Register) (now : Time) : Prop :=
  ∀ prior ∈ r.reached, prior.ticks ≤ now.ticks

def Pick.before (pick : Pick n) (now : Time) : Prop :=
  match pick with
  | .worker _ x => x.ticks ≤ now.ticks
  | .environment => True

theorem Step.before (step : Step w p world s pick event t) {now : Time}
    (earlier : s.reg.before now) (bounded : pick.before now) : t.reg.before now := by
  cases step with
  | environment | peer | wait | exhausted | contend | acquire => exact earlier
  | start => simpa [Register.before, Register.reached, Pick.before] using bounded
  | arm _ head | release _ head | retain _ head | service _ head => rw [head] at earlier; exact earlier
  | submit _ _ due =>
    simp [Register.before, Register.reached]
    exact Int.le_trans due bounded

theorem Prefix.before (trace : Prefix w p world s choices events t) {now : Time}
    (earlier : s.reg.before now) (bounded : ∀ c ∈ choices, c.before now) :
    t.reg.before now := by
  induction trace with
  | empty => exact earlier
  | next step _ ih =>
    exact ih (step.before earlier (bounded _ List.mem_cons_self))
      (fun _ member => bounded _ (List.mem_cons_of_mem _ member))

/-- The actual internal sample can follow arbitrary preemption. A future
target is unmodified; a successful timeout or an already-due return
cannot expose an early submission. No fairness premise occurs here. -/
theorem Prefix.runtime (trace : Prefix w p world (initial p) choices events t)
    (checked : p.Checked) (permitted : world.Fits) {prior deadline : Time}
    (pending : t.reg = .delaying prior deadline)
    (now : Time) (monotone : ∀ c ∈ choices, c.before now) :
    (now.ticks < deadline.ticks →
      Fits (now.ticks + margin) ∧ effective now deadline = deadline.ticks) ∧
    (effective now deadline ≤ now.ticks ↔ deadline.ticks ≤ now.ticks) ∧
    ∀ later : Time, now.ticks ≤ later.ticks → effective now deadline ≤ later.ticks →
      deadline.ticks ≤ later.ticks := by
  have valid := (trace.safe checked permitted (initial_safe w checked)).control
  have samples := trace.before (by simp [initial, Register.before, Register.reached]) monotone
  rw [pending] at valid samples
  exact w.period.runtime valid.2 now (samples prior rfl)

def Event.Timing (period : Period) : Event n → Prop
  | .arm prior target => target.ticks = prior.ticks + period.span.ticks ∧ target.ticks ≤ horizon
  | .submit target observed => target.ticks ≤ observed.ticks
  | .exhausted prior => horizon < prior.ticks + period.span.ticks
  | _ => True

theorem Step.timing (step : Step w p world s pick event t) : event.Timing w.period := by
  cases step with
  | arm _ _ ran => exact (w.period.arm_iff ..).mp ran
  | exhausted _ _ ran => exact (w.period.exhausted_iff ..).mp ran
  | submit _ _ due => exact due
  | _ => exact True.intro

theorem Prefix.timing (trace : Prefix w p world s choices events t) :
    ∀ e ∈ events, e.Timing w.period := by
  induction trace with
  | empty => simp
  | next step _ ih => exact List.forall_mem_cons.mpr ⟨step.timing, ih⟩

/-- On physical Linux traces the monotonic clock is nonnegative. This
restriction concerns the clock service only. Signed source arithmetic and
the abstract machine's reverse simulation keep their full domains. -/
theorem Prefix.nonnegative {n : Nat} {w : Worker n} {p : Program n}
    {world s choices events t} (trace : Prefix w p world s choices events t)
    (checked : p.Checked) (permitted : world.Fits) (before : Invariant w p s)
    (samples : ∀ now, .worker w.owner now ∈ choices → 0 ≤ now.ticks)
    (first : ∀ prior ∈ s.reg.reached, 0 ≤ prior.ticks) :
    ∀ prior ∈ t.reg.reached, 0 ≤ prior.ticks := by
  induction trace with
  | empty => exact first
  | next step _ ih =>
    apply ih (step.safe checked permitted before)
      (fun now member => samples now (List.mem_cons_of_mem _ member))
    cases step with
    | environment | peer | exhausted | wait | contend | acquire => exact first
    | arm _ head | release _ head | retain _ head | service _ head => rw [head] at first; exact first
    | @start now => simp [Register.reached, samples now List.mem_cons_self]
    | @submit now prior deadline _ pending =>
      have valid := before.control
      rw [pending] at valid first
      have start := first prior rfl
      have positive := w.period.bounds.1
      have value := ((w.period.arm_iff ..).mp valid.2).1
      simp [Register.reached, show 0 ≤ deadline.ticks by omega]

/-- The producer can only repeat its failed guard. Main and the peer
can still run, including further entry calls that update the object. -/
def Event.afterExhaustion (w : Worker n) (next : Time) : Event n → Prop
  | .environment => True
  | .exhausted prior => prior = next
  | .peer i _ => i ≠ w.owner
  | _ => False

theorem Step.exhausted_only (step : Step w p world s pick event t)
    {next : Time} (ready : s.core.phase w.owner = .ready) (head : s.reg = .current next)
    (full : advance next w.period.span = some .exhausted) :
    t.core.phase w.owner = .ready ∧ t.reg = .current next ∧ event.afterExhaustion w next := by
  cases step with
  | environment action => cases action <;> exact ⟨ready, head, True.intro⟩
  | peer other action =>
    have same := ((action.control w.owner).1 (by simpa using other)).resolve_right
      (by simp [ready])
    exact ⟨same.trans ready, head, other⟩
  | start phase | contend phase | acquire phase | release phase | retain phase | service phase =>
    simp [ready] at phase
  | arm _ prior ran =>
    cases Register.current.inj (prior.symm.trans head)
    simp [full] at ran
  | wait _ pending | submit _ pending => simp [head] at pending
  | exhausted _ prior =>
    exact ⟨ready, head, Register.current.inj (prior.symm.trans head)⟩

theorem Prefix.exhausted (trace : Prefix w p world s choices events t)
    {next : Time} (ready : s.core.phase w.owner = .ready) (head : s.reg = .current next)
    (full : advance next w.period.span = some .exhausted) :
    t.core.phase w.owner = .ready ∧ t.reg = .current next ∧
      ∀ e ∈ events, e.afterExhaustion w next := by
  induction trace with
  | empty => exact ⟨ready, head, by simp⟩
  | next step _ ih =>
    obtain ⟨still, current, first⟩ := step.exhausted_only ready head full
    obtain ⟨last, final, rest⟩ := ih still current
    exact ⟨last, final, List.forall_mem_cons.mpr ⟨first, rest⟩⟩

/-- If every peer is queued at exhaustion, all subsequent prefixes
preserve the queue and the store. This also recovers the single-worker
case, for which the peer premise is vacuous. -/
theorem Prefix.stalled (trace : Prefix w p world s choices events t)
    {next : Time} (ready : s.core.phase w.owner = .ready) (head : s.reg = .current next)
    (full : advance next w.period.span = some .exhausted)
    (blocked : ∀ i, i ≠ w.owner → s.core.phase i = .queued) :
    t.core.phase = s.core.phase ∧ t.core.store = s.core.store ∧
      events.filterMap (Event.visit w) = [] := by
  induction trace with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | @next s pick e u rest events final step _ ih =>
    obtain ⟨still, current, first⟩ := step.exhausted_only ready head full
    have same : u.core.phase = s.core.phase ∧ u.core.store = s.core.store ∧ e.visit w = none := by
      cases step with
      | environment action => cases action <;> exact ⟨rfl, rfl, rfl⟩
      | peer other action =>
        obtain ⟨_, rfl, none⟩ := action.queued (blocked _ other)
        exact ⟨rfl, rfl, none⟩
      | exhausted => exact ⟨rfl, rfl, rfl⟩
      | _ => contradiction
    obtain ⟨phases, frame, empty⟩ := ih still current (by rw [same.1]; exact blocked)
    exact ⟨phases.trans same.1, frame.trans same.2.1, by simp [same.2.2, empty]⟩

/-- There cannot be more successful submissions than available positive
ticks, even if every delay is already due. Only proof histories grow. -/
theorem Period.capacity {period : Period} {origin : Time} {deadlines : List Time}
    (targets : period.releases origin deadlines) :
    origin.ticks + (deadlines.length : Int) * period.span.ticks ≤ max horizon origin.ticks := by
  induction deadlines generalizing origin with
  | nil => simp; exact Int.le_max_right _ _
  | cons deadline rest ih =>
    obtain ⟨value, within, later⟩ := targets
    have bound := ih later
    rw [Int.max_eq_left within] at bound
    rw [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    exact Int.le_trans (by omega : _ ≤ horizon) (Int.le_max_left _ _)

/-- Witness the first iteration from every origin for which a release
fits. The selection may be late by any representable amount. -/
theorem first_release (checked : p.Checked) (ordinary : ¬p.Entry w.owner)
    (permitted : world.Fits) {origin deadline observed : Time}
    (armed : advance origin w.period.span = some (.arm deadline))
    (due : deadline.ticks ≤ observed.ticks) :
    ∃ result final, Prefix w p world (initial p)
      [.worker w.owner origin, .worker w.owner origin, .worker w.owner observed,
       .worker w.owner observed, .worker w.owner observed]
      [.clock origin, .arm origin deadline, .submit deadline observed, .acquire,
        .release deadline result] final ∧
      ActionAt p.schema world p.operations p.initial.store (p.request w.owner) result ∧
      final.core.store = result.store ∧ final.reg = .current deadline ∧
      final.core.phase w.owner = .ready := by
  let ready := p.initial.update w.owner .ready p.initial.store
  let pending := ready.update w.owner .waiting ready.store
  let held := pending.update w.owner .holding pending.store
  obtain ⟨result, action⟩ :=
    execute_action checked.valid permitted checked.actions checked.initial.fits (checked.typed w.owner)
  obtain ⟨_, found, _, ran, _⟩ := action.performed
  have opened : p.Open w.owner held.store :=
    fun b present target => (ordinary ⟨b, present, target⟩).elim
  have free : pending.Free := by
    intro i
    by_cases same : i = w.owner <;>
      simp [pending, ready, StaticTasks.State.update, same, Program.initial, Phase.Owns]
  have released : StaticTasks.Step p world held (.worker w.owner) (some ⟨w.owner, result⟩)
      (held.update w.owner .ready result.store) :=
    .release (by simp [held, StaticTasks.State.update]) opened found ran
      (by
        rintro ⟨i, queued, _⟩
        by_cases same : i = w.owner <;>
          simp [held, pending, ready, StaticTasks.State.update, same, Program.initial] at queued)
  refine ⟨result, ⟨held.update w.owner .ready result.store, .current deadline⟩, ?_,
    action, rfl, rfl, by simp [StaticTasks.State.update]⟩
  exact .next (.start rfl) (.next (.arm (by simp [StaticTasks.State.update]) rfl armed)
    (.next (.submit (by simp [StaticTasks.State.update]) rfl due)
      (.next (.acquire (by simp [StaticTasks.State.update])
        free)
        (.next (.release (by simp [StaticTasks.State.update]) rfl released) (.empty _)))))

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
