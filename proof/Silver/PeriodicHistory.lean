module

public import Silver.PeriodicPrefix

@[expose] public section

/-! Observable finite schedules. A pending expiration, a delayed lock
acquisition and a worker at the exhausted loop head are distinct states. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarProcedures (World)

variable {n : Nat}

inductive Prefix (w : Worker n) (p : Program n) (world : World) :
    State n → List Pick → List Event → State n → Prop
  | empty (s) : Prefix w p world s [] [] s
  | next {s pick event t rest events final}
      (step : Step w p world s pick event t)
      (tail : Prefix w p world t rest events final) :
      Prefix w p world s (pick :: rest) (event :: events) final

variable {w : Worker n} {p : Program n} {world : World}
  {s t : State n} {pick : Pick} {event : Event}
  {choices : List Pick} {events : List Event}

theorem run (checked : p.Checked) (ordinary : p.barrier = none)
    (permitted : world.Fits) (before : Invariant w p s) (schedule : List Pick) :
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

def Event.sample : Event → Option Time
  | .clock now => some now
  | _ => none

def Event.submitted : Event → Option Time
  | .submit deadline _ => some deadline
  | _ => none

def Event.completed : Event → Option Time
  | .release deadline _ => some deadline
  | _ => none

def Register.reached : Register → Option Time
  | .fresh => none
  | .current next | .delaying next _ => some next

def State.inFlight (w : Worker n) (s : State n) : List Time :=
  if s.core.phase w.owner = .waiting ∨ s.core.phase w.owner = .holding
  then s.reg.reached.toList else []

theorem Step.balance (step : Step w p world s pick event t) :
    s.inFlight w ++ event.submitted.toList = event.completed.toList ++ t.inFlight w := by
  cases step with
  | environment action => cases action <;> simp [State.inFlight, Event.submitted, Event.completed]
  | start phase | arm phase | wait phase | exhausted phase | submit phase | acquire phase =>
    simp [State.inFlight, Event.submitted, Event.completed, phase, StaticTasks.State.update, Register.reached]
  | release phase called =>
    simp [State.inFlight, Event.submitted, Event.completed, phase, called, StaticTasks.State.update,
      Register.reached]

private theorem filter_cons {α : Type} (f : Event → Option α) (e : Event) (es : List Event) :
    (e :: es).filterMap f = (f e).toList ++ es.filterMap f := by
  cases value : f e <;> simp [value]

/-- A submitted deadline accounts for exactly one action or the single
pending call. A delay without a submission creates no action. -/
theorem Prefix.balance (trace : Prefix w p world s choices events t) :
    s.inFlight w ++ events.filterMap Event.submitted =
      events.filterMap Event.completed ++ t.inFlight w := by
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
  | environment | acquire => exact later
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
  | release _ called =>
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

def Pick.before (pick : Pick) (now : Time) : Prop :=
  match pick with
  | .worker x => x.ticks ≤ now.ticks
  | .environment => True

theorem Step.before (step : Step w p world s pick event t) {now : Time}
    (earlier : s.reg.before now) (bounded : pick.before now) : t.reg.before now := by
  cases step with
  | environment | wait | exhausted | acquire => exact earlier
  | start => simpa [Register.before, Register.reached, Pick.before] using bounded
  | arm _ head | release _ head => rw [head] at earlier; exact earlier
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

def Event.Timing (period : Period) : Event → Prop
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

/-- With no representable successor inside the selected cutoff, subsequent
iterations re-evaluate just the guard. Main can still return. -/
theorem Prefix.exhausted (trace : Prefix w p world s choices events t)
    {next : Time} (ready : s.core.phase w.owner = .ready) (head : s.reg = .current next)
    (full : advance next w.period.span = some .exhausted) :
    t.core.phase = s.core.phase ∧ t.reg = .current next ∧ t.core.store = s.core.store ∧
      ∀ e ∈ events, e = .environment ∨ e = .exhausted next := by
  induction trace with
  | empty => exact ⟨rfl, head, rfl, by simp⟩
  | next step _ ih =>
    cases step with
    | environment action =>
      cases action <;>
        exact ⟨(ih ready head).1, (ih ready head).2.1, (ih ready head).2.2.1,
          List.forall_mem_cons.mpr ⟨.inl rfl, (ih ready head).2.2.2⟩⟩
    | start phase | acquire phase | release phase => simp [ready] at phase
    | arm _ prior ran =>
      cases Register.current.inj (prior.symm.trans head)
      simp [full] at ran
    | wait _ pending | submit _ pending => simp [head] at pending
    | exhausted _ prior =>
      have same := Register.current.inj (prior.symm.trans head)
      exact ⟨(ih ready head).1, (ih ready head).2.1, (ih ready head).2.2.1,
        List.forall_mem_cons.mpr ⟨.inr (congrArg Event.exhausted same), (ih ready head).2.2.2⟩⟩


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
theorem first_release (checked : p.Checked) (ordinary : p.barrier = none)
    (permitted : world.Fits) {origin deadline observed : Time}
    (armed : advance origin w.period.span = some (.arm deadline))
    (due : deadline.ticks ≤ observed.ticks) :
    ∃ result final, Prefix w p world (initial p)
      [.worker origin, .worker origin, .worker observed, .worker observed, .worker observed]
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
  have released : StaticTasks.Step p world held (.worker w.owner) (some ⟨w.owner, result⟩)
      (held.update w.owner .ready result.store) :=
    .release (by simp [held, StaticTasks.State.update]) (by simp [Program.Open, ordinary]) found ran
      (by rintro ⟨i, queued, _⟩; simp [held, StaticTasks.State.update, w.sole i] at queued)
  refine ⟨result, ⟨held.update w.owner .ready result.store, .current deadline⟩, ?_,
    action, rfl, rfl, by simp [StaticTasks.State.update]⟩
  exact .next (.start rfl) (.next (.arm (by simp [StaticTasks.State.update]) rfl armed)
    (.next (.submit (by simp [StaticTasks.State.update]) rfl due)
      (.next (.acquire (by simp [StaticTasks.State.update])
        (w.free (by simp [StaticTasks.State.update, Phase.Owns])))
        (.next (.release (by simp [StaticTasks.State.update]) rfl released) (.empty _)))))

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
