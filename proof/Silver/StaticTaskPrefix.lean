module

public import Silver.ProtectedActionHistory

@[expose] public section

/-! A fixed family of library tasks repeats one parameterless protected
procedure or entry per task. The environment executes a null Main. A schedule chooses
one worker or the environment at a time, including choices that have to wait.
No scheduling priority, fairness, or bound on the number of iterations is used. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks
open ScalarFunctions (Frame)
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)
open ScalarProcedures (World)

variable {n : Nat}

/-- Both fields use one-based declaration order. The Boolean cell index
counts every private component, including any preceding Integer cells. -/
structure Barrier where
  target : Nat
  cell : Nat
  deriving DecidableEq, Repr

/-- Ordinals refer to the protected completion table, with its actual component
schema. Different workers can select the same procedure. -/
structure Program (n : Nat) where
  schema : StateSchema
  operations : List Body
  target : Fin n → Nat
  barrier : Option Barrier

def Program.Entry (p : Program n) (i : Fin n) : Prop :=
  ∃ b, p.barrier = some b ∧ p.target i = b.target

/-- An ordinary procedure is always open. An entry reads just the declared
Boolean in the frame under the lock, without evaluating its body. -/
def Program.Open (p : Program n) (i : Fin n) (store : Frame) : Prop :=
  ∀ b, p.barrier = some b → p.target i = b.target → store.booleans b.cell = true

theorem Program.closed {p : Program n} {i : Fin n} {store} (closed : ¬p.Open i store) :
    p.Entry i := by
  apply Classical.byContradiction
  intro absent
  exact closed fun b someB target => False.elim (absent ⟨b, someB, target⟩)

structure Program.Checked (p : Program n) : Prop where
  nonempty : 0 < n
  valid : p.schema.Valid
  actions : ∀ id body, lookupRoutine p.operations id = some body → CheckedAction p.schema body
  sites : ∀ i, ∃ body, lookupRoutine p.operations (p.target i) = some body ∧
    body.signature = .procedure ⟨[]⟩
  cell : ∀ b, p.barrier = some b → ∃ initial,
    ⟨.boolean b.cell, .boolean, .boolean initial⟩ ∈ p.schema
  unique : ∀ i j, p.Entry i → p.Entry j → i = j
  ordinary : ∃ i, ¬p.Entry i

def Program.request (p : Program n) (i : Fin n) : Request := ⟨p.target i, []⟩

inductive Phase
  | dormant
  | ready
  | waiting
  | holding
  | queued
  | servicing
  deriving DecidableEq

def Phase.Owns (phase : Phase) : Prop := phase = .holding ∨ phase = .servicing

inductive Choice (n : Nat)
  | worker (i : Fin n)
  | environment
  deriving DecidableEq

structure State (n : Nat) where
  phase : Fin n → Phase
  mainReturned : Bool
  store : Frame

/-- The first schedule choice follows completion of library elaboration.
The source bridge must identify this store with the ordered initializer fold. -/
def Program.initial (p : Program n) : State n :=
  ⟨fun _ => .dormant, false, initialState p.schema⟩

def State.Active (s : State n) : Prop := ∀ i, s.phase i ≠ .dormant

def State.Free (s : State n) : Prop := ∀ i, ¬(s.phase i).Owns

/-- Evaluate the queue on the supplied frame. In particular this may be
the poststore of a procedure still holding the singleton. -/
def State.Due (s : State n) (p : Program n) (store : Frame) : Prop :=
  ∃ j, s.phase j = .queued ∧ p.Open j store

def State.MainEnabled (s : State n) : Prop := s.mainReturned = false ∧ s.Active

def State.Enabled (s : State n) : Choice n → Prop
  | .worker i => s.phase i ≠ .queued ∧ (s.phase i ≠ .waiting ∨ s.Free)
  | .environment => s.MainEnabled

def State.update (s : State n) (i : Fin n) (phase : Phase) (store : Frame) : State n :=
  ⟨fun j => if j = i then phase else s.phase j, s.mainReturned, store⟩

structure LockSafe (p : Program n) (s : State n) : Prop where
  fits : p.schema.Fits s.store
  exclusive : ∀ i j, (s.phase i).Owns → (s.phase j).Owns → i = j
  activated : s.mainReturned = true → s.Active
  queued : ∀ i, s.phase i = .queued → p.Entry i

structure Safe (p : Program n) (s : State n) extends LockSafe p s where
  service : (∃ i, s.phase i = .servicing) ↔ s.Due p s.store

/-- A visit records a completed body and its logical caller. The task
servicing a queued call on behalf of its caller can be a different worker. -/
structure Visit (n : Nat) where
  worker : Fin n
  result : Observation

/-- Activation is per worker. One worker can already be calling the object
while others are dormant. Waiting, acquisition and execution are separate.
On an open queued call the owner retains its lock between the two
dispatches. The only transfer of the protected frame in either step is
the raw body dispatch on the actual incoming frame. -/
inductive Step (p : Program n) (world : World) (s : State n) :
    Choice n → Option (Visit n) → State n → Prop
  | activate {i} (start : s.phase i = .dormant) :
      Step p world s (.worker i) none (s.update i .ready s.store)
  | submit {i} (looping : s.phase i = .ready) :
      Step p world s (.worker i) none (s.update i .waiting s.store)
  | wait {i} (pending : s.phase i = .waiting) (busy : ¬s.Free) :
      Step p world s (.worker i) none s
  | acquire {i} (pending : s.phase i = .waiting) (free : s.Free) :
      Step p world s (.worker i) none (s.update i .holding s.store)
  | enqueue {i} (held : s.phase i = .holding) (closed : ¬p.Open i s.store) :
      Step p world s (.worker i) none (s.update i .queued s.store)
  | blocked {i} (queued : s.phase i = .queued) :
      Step p world s (.worker i) none s
  | release {i body} {result : Observation} (held : s.phase i = .holding)
      (opened : p.Open i s.store)
      (found : lookupRoutine p.operations (p.target i) = some body)
      (ran : body.dispatch p.schema world s.store [] = some (result.store, result.returned))
      (clear : ¬s.Due p result.store) :
      Step p world s (.worker i) (some ⟨i, result⟩) (s.update i .ready result.store)
  | retain {i body} {result : Observation} (held : s.phase i = .holding)
      (opened : p.Open i s.store)
      (found : lookupRoutine p.operations (p.target i) = some body)
      (ran : body.dispatch p.schema world s.store [] = some (result.store, result.returned))
      (due : s.Due p result.store) :
      Step p world s (.worker i) (some ⟨i, result⟩) (s.update i .servicing result.store)
  | service {i j body} {result : Observation} (held : s.phase i = .servicing)
      (queued : s.phase j = .queued) (opened : p.Open j s.store)
      (found : lookupRoutine p.operations (p.target j) = some body)
      (ran : body.dispatch p.schema world s.store [] = some (result.store, result.returned)) :
      Step p world s (.worker i) (some ⟨j, result⟩)
        ((s.update j .ready result.store).update i .ready result.store)
  | main (enabled : s.MainEnabled) :
      Step p world s .environment none {s with mainReturned := true}
  | await (blocked : ¬s.MainEnabled) :
      Step p world s .environment none s

variable {p : Program n} {world : World} {s t : State n} {pick : Choice n} {event : Option (Visit n)}

theorem Program.Checked.initial (checked : p.Checked) : Safe p p.initial :=
  ⟨⟨initialState_fits checked.valid, by simp [Program.initial, Phase.Owns],
    by simp [Program.initial], by simp [Program.initial]⟩, by simp [Program.initial, State.Due]⟩

theorem Program.Checked.typed (checked : p.Checked) (i : Fin n) :
    (p.request i).Fits p.operations := by
  obtain ⟨body, found, kind⟩ := checked.sites i
  exact ⟨body, found, by rw [kind]; exact True.intro⟩

/-- Every control choice is possible, including a release. In particular
there is no transition that treats a failed dispatch as a wait. -/
theorem Program.Checked.step (checked : p.Checked) (permitted : world.Fits)
    (safe : Safe p s) (choice : Choice n) : ∃ event t, Step p world s choice event t := by
  cases choice with
  | environment =>
    by_cases enabled : s.MainEnabled
    · exact ⟨_, _, .main enabled⟩
    · exact ⟨_, _, .await enabled⟩
  | worker i =>
    cases phase : s.phase i with
    | dormant => exact ⟨_, _, .activate phase⟩
    | ready => exact ⟨_, _, .submit phase⟩
    | waiting =>
      by_cases free : s.Free
      · exact ⟨_, _, .acquire phase free⟩
      · exact ⟨_, _, .wait phase free⟩
    | queued => exact ⟨_, _, .blocked phase⟩
    | holding =>
      by_cases opened : p.Open i s.store
      · obtain ⟨result, action⟩ :=
          execute_action checked.valid permitted checked.actions safe.fits (checked.typed i)
        obtain ⟨_, found, _, ran, _⟩ := action.performed
        by_cases due : s.Due p result.store
        · exact ⟨_, _, .retain (result := result) phase opened found ran due⟩
        · exact ⟨_, _, .release (result := result) phase opened found ran due⟩
      · exact ⟨_, _, .enqueue phase opened⟩
    | servicing =>
      obtain ⟨j, queued, opened⟩ := safe.service.mp ⟨i, phase⟩
      obtain ⟨result, action⟩ :=
        execute_action checked.valid permitted checked.actions safe.fits (checked.typed j)
      obtain ⟨_, found, _, ran, _⟩ := action.performed
      exact ⟨_, _, .service (result := result) phase queued opened found ran⟩

/-- There cannot already be a call on the queue when another call on
the entry reaches its barrier. No queue bound is assumed by enqueue. -/
theorem Safe.queue_unique (before : Safe p s) (checked : p.Checked)
    {i j} (first : s.phase i = .queued) (second : s.phase j = .queued) : i = j :=
  checked.unique _ _ (before.queued _ first) (before.queued _ second)

theorem Safe.queue_empty (before : Safe p s) (checked : p.Checked)
    {i} (held : s.phase i = .holding) (entry : p.Entry i) : ∀ j, s.phase j ≠ .queued := by
  intro j queued
  have eq := checked.unique i j entry (before.queued j queued)
  subst j
  simp [held] at queued

private theorem LockSafe.update (safe : LockSafe p s) {i : Fin n} {phase : Phase} {store}
    (active : phase ≠ .dormant) (lock : phase.Owns → ∀ j, (s.phase j).Owns → j = i)
    (entry : phase = .queued → p.Entry i)
    (fits : p.schema.Fits store) : LockSafe p (s.update i phase store) := by
  refine ⟨fits, ?_, ?_, ?_⟩
  · intro j k first second
    simp only [State.update] at first second
    split at first <;> split at second
    · exact ‹j = i›.trans ‹k = i›.symm
    · exact False.elim (‹k ≠ i› (lock first k second))
    · exact False.elim (‹j ≠ i› (lock second j first))
    · exact safe.exclusive j k first second
  · intro returned j
    simp only [State.update]
    split
    · exact active
    · exact safe.activated returned j
  · intro j queued
    simp only [State.update] at queued
    split at queued
    · subst j
      exact entry queued
    · exact safe.queued j queued

private theorem State.same_due {i : Fin n} {phase : Phase} {store frame : Frame}
    (before : s.phase i ≠ .queued) (after : phase ≠ .queued) :
    (s.update i phase store).Due p frame ↔ s.Due p frame := by
  apply exists_congr
  intro j
  by_cases same : j = i <;> simp [State.update, same, before, after]

private theorem State.same_service {i : Fin n} {phase : Phase} {store : Frame}
    (before : s.phase i ≠ .servicing) (after : phase ≠ .servicing) :
    (∃ j, (s.update i phase store).phase j = .servicing) ↔ ∃ j, s.phase j = .servicing := by
  apply exists_congr
  intro j
  by_cases same : j = i <;> simp [State.update, same, before, after]

private theorem Safe.move (safe : Safe p s) {i : Fin n} {phase : Phase}
    (old : s.phase i ≠ .servicing ∧ s.phase i ≠ .queued)
    (active : phase ≠ .dormant) (regular : phase ≠ .servicing ∧ phase ≠ .queued)
    (lock : phase.Owns → s.Free) : Safe p (s.update i phase s.store) := by
  refine ⟨safe.toLockSafe.update active (fun h j owns => (lock h j owns).elim)
    (fun queued => (regular.2 queued).elim) safe.fits, ?_⟩
  rw [State.same_service old.1 regular.1, State.same_due old.2 regular.2]
  exact safe.service

private theorem Safe.holding (safe : Safe p s) {i} (held : s.phase i = .holding) :
    ¬∃ j, s.phase j = .servicing := by
  rintro ⟨j, servicing⟩
  cases safe.exclusive i j (.inl held) (.inr servicing)
  simp [held] at servicing

private theorem Safe.enqueue (safe : Safe p s) (checked : p.Checked)
    {i} (held : s.phase i = .holding) (closed : ¬p.Open i s.store) :
    Safe p (s.update i .queued s.store) := by
  have entry := Program.closed closed
  refine ⟨safe.toLockSafe.update (by decide) (by simp [Phase.Owns]) (fun _ => entry) safe.fits, ?_⟩
  rw [State.same_service (by simp [held]) (by decide)]
  constructor
  · exact fun h => (safe.holding held h).elim
  · rintro ⟨j, queued, opened⟩
    by_cases same : j = i
    · subst j
      exact (closed opened).elim
    · simp [State.update, same, safe.queue_empty checked held entry j] at queued

private theorem Safe.release (safe : Safe p s) {i store}
    (held : s.phase i = .holding) (fits : p.schema.Fits store) (clear : ¬s.Due p store) :
    Safe p (s.update i .ready store) := by
  refine ⟨safe.toLockSafe.update (by decide) (by simp [Phase.Owns]) (by simp) fits, ?_⟩
  rw [State.same_service (by simp [held]) (by decide), State.same_due (by simp [held]) (by decide)]
  exact iff_of_false (safe.holding held) clear

private theorem Safe.retain (safe : Safe p s) {i store}
    (held : s.phase i = .holding) (fits : p.schema.Fits store) (due : s.Due p store) :
    Safe p (s.update i .servicing store) := by
  refine ⟨safe.toLockSafe.update (by decide) (fun _ j owns => safe.exclusive j i owns (.inl held))
    (by simp) fits, ?_⟩
  rw [State.same_due (by simp [held]) (by decide)]
  exact iff_of_true ⟨i, by simp [State.update]⟩ due

private theorem Safe.finish (safe : Safe p s) (checked : p.Checked) {i j store}
    (held : s.phase i = .servicing) (queued : s.phase j = .queued)
    (fits : p.schema.Fits store) :
    Safe p ((s.update j .ready store).update i .ready store) := by
  have woke : LockSafe p (s.update j .ready store) :=
    safe.toLockSafe.update (by decide) (by simp [Phase.Owns]) (by simp) fits
  refine ⟨woke.update (by decide) (by simp [Phase.Owns]) (by simp) fits, ?_⟩
  apply iff_of_false
  · rintro ⟨k, owner⟩
    simp only [State.update] at owner
    split at owner
    · contradiction
    split at owner
    · contradiction
    exact ‹k ≠ i› (safe.exclusive k i (.inr owner) (.inr held))
  · rintro ⟨k, waiting, _⟩
    simp only [State.update] at waiting
    split at waiting
    · contradiction
    split at waiting
    · contradiction
    exact ‹k ≠ j› (safe.queue_unique checked waiting queued)

/-- Recover the original body execution for any observed raw dispatch,
rather than assuming that the schedule carries a safety witness. -/
theorem Program.Checked.action (checked : p.Checked) (permitted : world.Fits)
    (safe : Safe p s) {i : Fin n} {body : Body} {result : Observation}
    (found : lookupRoutine p.operations (p.target i) = some body)
    (ran : body.dispatch p.schema world s.store [] = some (result.store, result.returned)) :
    ActionAt p.schema world p.operations s.store (p.request i) result ∧ result.returned.outputs = [] := by
  obtain ⟨actual, performed⟩ := execute_action checked.valid permitted checked.actions safe.fits (checked.typed i)
  obtain ⟨_, selected, _, dispatched, typed, _⟩ := performed.performed
  cases Option.some.inj (selected.symm.trans found)
  have equal : actual = result := by
    have pair := Option.some.inj (dispatched.symm.trans ran)
    cases actual
    cases result
    cases pair
    rfl
  subst actual
  obtain ⟨_, chosen, signature⟩ := checked.sites i
  cases Option.some.inj (chosen.symm.trans found)
  rw [signature] at typed
  exact ⟨performed, List.length_eq_zero_iff.mp typed.length_eq.symm⟩

theorem Step.safe (step : Step p world s pick event t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s) :
    Safe p t ∧ match event with
      | none => t.store = s.store
      | some visit => t.store = visit.result.store ∧
          ActionAt p.schema world p.operations s.store (p.request visit.worker) visit.result ∧
          visit.result.returned.outputs = [] := by
  cases step with
  | activate start | submit start =>
    exact ⟨before.move (by simp [start]) (by decide) (by decide) (by simp [Phase.Owns]), rfl⟩
  | wait | blocked | await => exact ⟨before, rfl⟩
  | acquire pending free =>
    exact ⟨before.move (by simp [pending]) (by decide) (by decide) (fun _ => free), rfl⟩
  | enqueue held closed => exact ⟨before.enqueue checked held closed, rfl⟩
  | @release i body result held _ found ran clear =>
    have actual := checked.action permitted before (i := i) (result := result) found ran
    exact ⟨before.release held actual.1.fits clear, rfl, actual⟩
  | @retain i body result held _ found ran due =>
    have actual := checked.action permitted before (i := i) (result := result) found ran
    exact ⟨before.retain held actual.1.fits due, rfl, actual⟩
  | @service i j body result held queued _ found ran =>
    have actual := checked.action permitted before (i := j) (result := result) found ran
    exact ⟨before.finish checked held queued actual.1.fits, rfl, actual⟩
  | main enabled =>
    exact ⟨⟨⟨before.fits, before.exclusive, fun _ => enabled.2, before.queued⟩, before.service⟩, rfl⟩

/-- Another worker may only wake a queued caller. No worker becomes dormant
again. Main returns at most once, even during an extended wait. -/
theorem Step.control (step : Step p world s pick event t) (i : Fin n) :
    (pick ≠ .worker i → t.phase i = s.phase i ∨ s.phase i = .queued ∧ t.phase i = .ready) ∧
    (s.phase i ≠ .dormant → t.phase i ≠ .dormant) ∧
    (s.mainReturned = true → t.mainReturned = true) := by
  cases step <;> simp [State.update, ne_comm] <;> grind

/-- The paused worker retains its lock and exact frame, including in
the interval before servicing a queued call on the updated store. -/
theorem Step.exclusion (step : Step p world s pick event t) (before : Safe p s)
    {i : Fin n} (held : (s.phase i).Owns) (other : pick ≠ .worker i) :
    t.phase i = s.phase i ∧ t.store = s.store ∧ event = none := by
  refine ⟨((step.control i).1 other).resolve_right ?_, ?_⟩
  · rintro ⟨queued, _⟩
    simp [Phase.Owns, queued] at held
  cases step with
  | @release j _ _ owner | @retain j _ _ owner =>
    exact False.elim (other (congrArg Choice.worker (before.exclusive j i (.inl owner) held)))
  | @service j _ _ _ owner =>
    exact False.elim (other (congrArg Choice.worker (before.exclusive j i (.inr owner) held)))
  | _ => exact ⟨rfl, rfl⟩

theorem Step.progress (step : Step p world s pick event t) (enabled : s.Enabled pick) : t ≠ s := by
  intro same
  cases step with
  | @activate i start | @submit i start | @acquire i start _ | @enqueue i start _
  | @release i _ _ start | @retain i _ _ start | @service i _ _ _ start =>
    have changed := congrArg (fun x => State.phase x i) same
    simp [State.update, start] at changed
  | wait pending busy => exact enabled.2.elim (fun h => h pending) busy
  | blocked queued => exact enabled.1 queued
  | main ready =>
    have changed := congrArg State.mainReturned same
    simp [ready.1] at changed
  | await blocked => exact blocked enabled

/-- With the lock free, an ordinary worker can advance even if the entry
stays closed forever. Otherwise its owner can advance. -/
theorem Program.Checked.progress (checked : p.Checked) (permitted : world.Fits) (before : Safe p s) :
    ∃ i event t, Step p world s (.worker i) event t ∧ t ≠ s := by
  have runnable : ∃ i, s.Enabled (.worker i) := by
    by_cases free : s.Free
    · obtain ⟨i, ordinary⟩ := checked.ordinary
      exact ⟨i, fun queued => ordinary (before.queued i queued), .inr free⟩
    · apply Classical.byContradiction
      intro blocked
      apply free
      intro i held
      rcases held with h | h <;>
        exact blocked ⟨i, by simp [State.Enabled, h]⟩
  obtain ⟨i, enabled⟩ := runnable
  obtain ⟨event, t, step⟩ := checked.step permitted before (.worker i)
  exact ⟨i, event, t, step, step.progress enabled⟩

end Silver.Packages.ProtectedObjects.StaticTasks
