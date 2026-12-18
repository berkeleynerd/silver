module

public import Silver.PeriodicTime
public import Silver.StaticTaskQueue

@[expose] public section

/-! The periodic alternative refines exactly one ordinary procedural
worker. Preserve the original task step relation for the protected call,
Main and activation. Timing steps extend the ready phase outside the lock. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarProcedures (World)

variable {n : Nat}

structure Worker (n : Nat) where
  owner : Fin n
  period : Period

/-- The previous deadline is a history witness, never another source
variable. Only Next, the constant Period and finite control persist. -/
inductive Register
  | fresh
  | current (next : Time)
  | delaying (prior next : Time)
  deriving DecidableEq, Repr

structure State (n : Nat) where
  core : StaticTasks.State n
  reg : Register

def initial (p : Program n) : State n := ⟨p.initial, .fresh⟩

/-- A worker selection supplies the time base at the selected step.
Only activation's Clock and the implicit time input to delay inspect it.
There is no source-level read of Clock after each wake. -/
inductive Pick (n : Nat)
  | environment
  | worker (i : Fin n) (now : Time)
  deriving DecidableEq, Repr

/-- A peer runs its own untimed loop. A retained procedure body has
already run, but the producer cannot return until service. That second
visit belongs to the queued caller, even though the producer runs it. -/
inductive Event (n : Nat)
  | peer (i : Fin n) (visit : Option (Visit n))
  | environment
  | clock (origin : Time)
  | arm (prior deadline : Time)
  | wait (deadline : Time)
  | submit (deadline observed : Time)
  | contend
  | acquire
  | release (deadline : Time) (result : Observation)
  | retain (deadline : Time) (result : Observation)
  | service (deadline : Time) (caller : Fin n) (result : Observation)
  | exhausted (next : Time)

/-- Remove pure time steps. Submission follows expiration, never the
mere assignment of Next. -/
def Event.selection (w : Worker n) : Event n → Option (Choice n)
  | .environment => some .environment
  | .peer i _ => some (.worker i)
  | .clock _ | .submit .. | .contend | .acquire | .release .. | .retain .. | .service .. =>
    some (.worker w.owner)
  | .arm .. | .wait _ | .exhausted _ => none

def Event.visit (w : Worker n) : Event n → Option (Visit n)
  | .peer _ visit => visit
  | .release _ result | .retain _ result => some ⟨w.owner, result⟩
  | .service _ caller result => some ⟨caller, result⟩
  | _ => none

def Event.clockInput : Event n → Bool
  | .clock _ | .wait _ | .submit .. => true
  | _ => false

structure Invariant (w : Worker n) (p : Program n) (s : State n) : Prop where
  core : Safe p s.core
  control : match s.reg with
    | .fresh => s.core.phase w.owner = .dormant
    | .current _ => s.core.phase w.owner ≠ .dormant
    | .delaying prior next =>
      s.core.phase w.owner = .ready ∧ advance prior w.period.span = some (.arm next)

/-- Operational rules have no safety premise. In particular a failed
arithmetic operation cannot be mistaken for the no-op exhaustion branch. -/
inductive Step (w : Worker n) (p : Program n) (world : World) (s : State n) :
    Pick n → Event n → State n → Prop
  | environment {t} (step : StaticTasks.Step p world s.core .environment none t) :
      Step w p world s .environment .environment ⟨t, s.reg⟩
  | peer {i now visit t} (other : i ≠ w.owner)
      (action : StaticTasks.Step p world s.core (.worker i) visit t) :
      Step w p world s (.worker i now) (.peer i visit) ⟨t, s.reg⟩
  | start {now} (dormant : s.core.phase w.owner = .dormant) :
      Step w p world s (.worker w.owner now) (.clock now)
        ⟨s.core.update w.owner .ready s.core.store, .current now⟩
  | arm {now prior deadline} (ready : s.core.phase w.owner = .ready)
      (head : s.reg = .current prior)
      (ran : advance prior w.period.span = some (.arm deadline)) :
      Step w p world s (.worker w.owner now) (.arm prior deadline)
        ⟨s.core, .delaying prior deadline⟩
  | exhausted {now prior} (ready : s.core.phase w.owner = .ready)
      (head : s.reg = .current prior)
      (ran : advance prior w.period.span = some .exhausted) :
      Step w p world s (.worker w.owner now) (.exhausted prior) s
  | wait {now prior deadline} (ready : s.core.phase w.owner = .ready)
      (pending : s.reg = .delaying prior deadline) (early : now.ticks < deadline.ticks) :
      Step w p world s (.worker w.owner now) (.wait deadline) s
  | submit {now prior deadline} (ready : s.core.phase w.owner = .ready)
      (pending : s.reg = .delaying prior deadline) (due : deadline.ticks ≤ now.ticks) :
      Step w p world s (.worker w.owner now) (.submit deadline now)
        ⟨s.core.update w.owner .waiting s.core.store, .current deadline⟩
  | contend {now} (pending : s.core.phase w.owner = .waiting) (busy : ¬s.core.Free) :
      Step w p world s (.worker w.owner now) .contend s
  | acquire {now} (pending : s.core.phase w.owner = .waiting) (free : s.core.Free) :
      Step w p world s (.worker w.owner now) .acquire
        ⟨s.core.update w.owner .holding s.core.store, s.reg⟩
  | release {now deadline result} (held : s.core.phase w.owner = .holding)
      (called : s.reg = .current deadline)
      (action : StaticTasks.Step p world s.core (.worker w.owner) (some ⟨w.owner, result⟩)
        (s.core.update w.owner .ready result.store)) :
      Step w p world s (.worker w.owner now) (.release deadline result)
        ⟨s.core.update w.owner .ready result.store, .current deadline⟩
  | retain {now deadline result} (held : s.core.phase w.owner = .holding)
      (called : s.reg = .current deadline)
      (action : StaticTasks.Step p world s.core (.worker w.owner) (some ⟨w.owner, result⟩)
        (s.core.update w.owner .servicing result.store)) :
      Step w p world s (.worker w.owner now) (.retain deadline result)
        ⟨s.core.update w.owner .servicing result.store, .current deadline⟩
  | service {now deadline i result} (held : s.core.phase w.owner = .servicing)
      (called : s.reg = .current deadline) (queued : s.core.phase i = .queued)
      (action : StaticTasks.Step p world s.core (.worker w.owner) (some ⟨i, result⟩)
        ((s.core.update i .ready result.store).update w.owner .ready result.store)) :
      Step w p world s (.worker w.owner now) (.service deadline i result)
        ⟨(s.core.update i .ready result.store).update w.owner .ready result.store, .current deadline⟩

variable {w : Worker n} {p : Program n} {world : World}
  {s t : State n} {pick : Pick n} {event : Event n}

theorem initial_safe (w : Worker n) (checked : p.Checked) :
    Invariant w p (initial p) := ⟨checked.initial, rfl⟩

theorem Step.erase (step : Step w p world s pick event t) :
    match event.selection w with
    | none => t.core = s.core ∧ event.visit w = none
    | some choice => StaticTasks.Step p world s.core choice (event.visit w) t.core := by
  cases step with
  | environment step => exact step
  | peer _ action => exact action
  | start dormant => exact StaticTasks.Step.activate dormant
  | arm | wait | exhausted => exact ⟨rfl, rfl⟩
  | submit ready => exact StaticTasks.Step.submit ready
  | contend pending busy => exact StaticTasks.Step.wait pending busy
  | acquire pending free => exact StaticTasks.Step.acquire pending free
  | release _ _ action | retain _ _ action | service _ _ _ action => exact action

theorem Step.safe (step : Step w p world s pick event t)
    (checked : p.Checked) (permitted : world.Fits) (before : Invariant w p s) :
    Invariant w p t := by
  constructor
  · have projection := step.erase
    cases erased : event.selection w with
    | none =>
      rw [erased] at projection
      rw [projection.1]
      exact before.core
    | some choice =>
      rw [erased] at projection
      exact (StaticTasks.Step.safe projection checked permitted before.core).1
  · have prior := before.control
    cases step with
    | environment action =>
      cases action <;> exact prior
    | peer other action =>
      have movement := (action.control w.owner).1 (by simpa using other)
      rcases movement with same | ⟨queued, woke⟩
      · simp only [same]
        exact prior
      · cases registered : s.reg <;> simp [registered, queued, woke] at prior ⊢
    | start | submit | release | retain | service =>
      simp [StaticTasks.State.update]
    | arm ready _ ran => exact ⟨ready, ran⟩
    | exhausted | wait | contend => exact prior
    | acquire pending _ =>
      cases current : s.reg <;> simp [current, pending, StaticTasks.State.update] at prior ⊢

/-- The producer can sample or wait while the consumer owns the lock.
Neither the time input nor its control update touches the protected store. -/
theorem Step.outside (step : Step w p world s pick event t) (input : event.clockInput = true) :
    ¬(s.core.phase w.owner).Owns ∧ ¬(t.core.phase w.owner).Owns ∧
      t.core.store = s.core.store ∧ event.visit w = none := by
  cases step with
  | start phase | wait phase | submit phase =>
    refine ⟨?_, ?_, rfl, rfl⟩ <;> simp [StaticTasks.State.update, phase, Phase.Owns]
  | _ => contradiction

theorem Step.singleton_outside (step : Step w p world s pick event t)
    (one : n = 1) (input : event.clockInput = true) : s.core.Free ∧ t.core.Free := by
  have outside := step.outside input
  have sole (i : Fin n) : i = w.owner := Fin.ext (by omega)
  exact ⟨fun i => sole i ▸ outside.1, fun i => sole i ▸ outside.2.1⟩

theorem Invariant.current (before : Invariant w p s)
    (calling : (s.core.phase w.owner).Owns) :
    ∃ next, s.reg = .current next := by
  have valid := before.control
  cases registered : s.reg with
  | current => exact ⟨_, rfl⟩
  | fresh | delaying =>
    rcases calling with h | h <;> simp [registered, h] at valid

/-- Every selection has a successor. A held action executes to a result on
the incoming frame. There is no fallback wait for a failed dispatch. -/
theorem exists_step (checked : p.Checked) (ordinary : ¬p.Entry w.owner)
    (permitted : world.Fits) (before : Invariant w p s) (choice : Pick n) :
    ∃ event t, Step w p world s choice event t := by
  cases choice with
  | environment =>
    by_cases enabled : s.core.MainEnabled
    · exact ⟨_, _, .environment (.main enabled)⟩
    · exact ⟨_, _, .environment (.await enabled)⟩
  | worker i now =>
    by_cases owner : i = w.owner
    case neg =>
      obtain ⟨_, _, action⟩ := checked.step permitted before.core (.worker i)
      exact ⟨_, _, .peer owner action⟩
    subst i
    cases phase : s.core.phase w.owner with
    | dormant => exact ⟨_, _, .start phase⟩
    | ready =>
      cases registered : s.reg with
      | fresh =>
        have valid := before.control
        simp [registered, phase] at valid
      | current prior =>
        obtain ⟨u, ran⟩ := no_fault prior _ w.period.bounds.1
        cases u with
        | arm => exact ⟨_, _, .arm phase registered ran⟩
        | exhausted => exact ⟨_, _, .exhausted phase registered ran⟩
      | delaying prior deadline =>
        by_cases due : deadline.ticks ≤ now.ticks
        · exact ⟨_, _, .submit phase registered due⟩
        · exact ⟨_, _, .wait phase registered (by omega)⟩
    | waiting =>
      by_cases free : s.core.Free
      · exact ⟨_, _, .acquire phase free⟩
      · exact ⟨_, _, .contend phase free⟩
    | holding =>
      obtain ⟨next, called⟩ := before.current (.inl phase)
      obtain ⟨result, action⟩ :=
        execute_action checked.valid permitted checked.actions before.core.fits (checked.typed w.owner)
      obtain ⟨_, found, _, ran, _⟩ := action.performed
      have opened : p.Open w.owner s.core.store :=
        fun b present target => (ordinary ⟨b, present, target⟩).elim
      by_cases due : s.core.Due p result.store
      · exact ⟨_, _, .retain phase called (.retain (result := result) phase opened found ran due)⟩
      · exact ⟨_, _, .release phase called (.release (result := result) phase opened found ran due)⟩
    | queued => exact (ordinary (before.core.queued _ phase)).elim
    | servicing =>
      obtain ⟨next, called⟩ := before.current (.inr phase)
      obtain ⟨j, queued, opened⟩ := before.core.service.mp ⟨_, phase⟩
      obtain ⟨result, action⟩ :=
        execute_action checked.valid permitted checked.actions before.core.fits (checked.typed j)
      obtain ⟨_, found, _, ran, _⟩ := action.performed
      exact ⟨_, _, .service phase called queued
        (.service (result := result) phase queued opened found ran)⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
