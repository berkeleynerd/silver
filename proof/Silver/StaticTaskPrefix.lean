module

public import Silver.ProtectedActionHistory

@[expose] public section

/-! A fixed family of library tasks repeats one parameterless protected
procedure per task. The environment executes a null Main. A schedule chooses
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

structure Program.Checked (p : Program n) : Prop where
  nonempty : 0 < n
  valid : p.schema.Valid
  actions : ∀ id body, lookupRoutine p.operations id = some body → CheckedAction p.schema body
  sites : ∀ i, ∃ body, lookupRoutine p.operations (p.target i) = some body ∧
    body.signature = .procedure ⟨[]⟩

def Program.request (p : Program n) (i : Fin n) : Request := ⟨p.target i, []⟩

inductive Phase
  | dormant
  | ready
  | waiting
  | holding
  deriving DecidableEq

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

def State.Free (s : State n) : Prop := ∀ i, s.phase i ≠ .holding

def State.MainEnabled (s : State n) : Prop := s.mainReturned = false ∧ s.Active

def State.Enabled (s : State n) : Choice n → Prop
  | .worker i => s.phase i ≠ .waiting ∨ s.Free
  | .environment => s.MainEnabled

def State.update (s : State n) (i : Fin n) (phase : Phase) (store : Frame) : State n :=
  ⟨fun j => if j = i then phase else s.phase j, s.mainReturned, store⟩

structure Safe (p : Program n) (s : State n) : Prop where
  fits : p.schema.Fits s.store
  exclusive : ∀ i j, s.phase i = .holding → s.phase j = .holding → i = j
  activated : s.mainReturned = true → s.Active

/-- Retain the identity of the executing worker even when several call
the same slot. The procedure has no caller-visible result or copy-back. -/
structure Visit (n : Nat) where
  worker : Fin n
  result : Observation

/-- Activation is per worker. One worker can already be calling the object
while others are dormant. Waiting, acquisition and execution are separate.
The shared transfer occurs at release, after an interval in which the other
workers cannot access the store. Its only dynamic premise is success of the
selected dispatch on the actual incoming frame. -/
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
  | release {i body} {result : Observation} (held : s.phase i = .holding)
      (found : lookupRoutine p.operations (p.target i) = some body)
      (ran : body.dispatch p.schema world s.store [] = some (result.store, result.returned)) :
      Step p world s (.worker i) (some ⟨i, result⟩) (s.update i .ready result.store)
  | main (enabled : s.MainEnabled) :
      Step p world s .environment none {s with mainReturned := true}
  | await (blocked : ¬s.MainEnabled) :
      Step p world s .environment none s

variable {p : Program n} {world : World} {s t : State n} {pick : Choice n} {event : Option (Visit n)}

theorem Program.Checked.initial (checked : p.Checked) : Safe p p.initial :=
  ⟨initialState_fits checked.valid, by simp [Program.initial], by simp [Program.initial]⟩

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
    | holding =>
      obtain ⟨result, action⟩ := execute_action checked.valid permitted checked.actions safe.fits (checked.typed i)
      obtain ⟨_, found, _, ran, _⟩ := action.performed
      exact ⟨_, _, .release (result := result) phase found ran⟩

private theorem Safe.update (safe : Safe p s) {i : Fin n} {phase : Phase} {store}
    (active : phase ≠ .dormant) (lock : phase = .holding → s.Free)
    (fits : p.schema.Fits store) : Safe p (s.update i phase store) := by
  refine ⟨fits, ?_, ?_⟩
  · intro j k first second
    simp only [State.update] at first second
    split at first <;> split at second
    · exact ‹j = i›.trans ‹k = i›.symm
    · exact False.elim (lock first k second)
    · exact False.elim (lock second j first)
    · exact safe.exclusive j k first second
  · intro returned j
    simp only [State.update]
    split
    · exact active
    · exact safe.activated returned j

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
  | activate => exact ⟨before.update (by decide) (by intro h; cases h) before.fits, rfl⟩
  | submit => exact ⟨before.update (by decide) (by intro h; cases h) before.fits, rfl⟩
  | wait => exact ⟨before, rfl⟩
  | acquire _ free => exact ⟨before.update (by decide) (fun _ => free) before.fits, rfl⟩
  | @release i body result _ found ran =>
    have actual := checked.action permitted before (result := result) found ran
    exact ⟨before.update (by decide) (by intro h; cases h) actual.1.fits, rfl, actual⟩
  | main enabled => exact ⟨⟨before.fits, before.exclusive, fun _ => enabled.2⟩, rfl⟩
  | await => exact ⟨before, rfl⟩

/-- No worker controls another task's program counter. Once activated, a
worker stays in the loop, even after Main returns. -/
theorem Step.control (step : Step p world s pick event t) (i : Fin n) :
    (pick ≠ .worker i → t.phase i = s.phase i) ∧
    (s.phase i ≠ .dormant → t.phase i ≠ .dormant) ∧
    (s.mainReturned = true → t.mainReturned = true) := by
  cases step <;> simp [State.update, ne_comm] <;> grind

/-- While a worker owns the lock, all steps by others leave the frame on
which it acquired the lock intact. They may still activate or start waiting. -/
theorem Step.exclusion (step : Step p world s pick event t) (before : Safe p s)
    {i : Fin n} (held : s.phase i = .holding) (other : pick ≠ .worker i) :
    t.phase i = .holding ∧ t.store = s.store ∧ event = none := by
  refine ⟨(step.control i).1 other |>.trans held, ?_⟩
  cases step with
  | @release j _ _ owner =>
    exact False.elim (other (congrArg Choice.worker (before.exclusive j i owner held)))
  | _ => exact ⟨rfl, rfl⟩

/-- A selected runnable task must advance. The only unchanged states
represent a contended lock, unfinished activation, or waiting after Main. -/
theorem Step.progress (step : Step p world s pick event t) (enabled : s.Enabled pick) : t ≠ s := by
  intro same
  cases step with
  | @activate i start | @submit i start | @acquire i start _ | @release i _ _ start _ _ =>
    have changed := congrArg (fun x => State.phase x i) same
    simp [State.update, start] at changed
  | wait pending busy => exact enabled.elim (fun h => h pending) busy
  | main ready =>
    have changed := congrArg State.mainReturned same
    simp [ready.1] at changed
  | await blocked => exact blocked enabled

/-- With a nonempty family there is always a worker that can advance.
This includes every state in which Main has already returned. -/
theorem Program.Checked.progress (checked : p.Checked) (permitted : world.Fits) (before : Safe p s) :
    ∃ i event t, Step p world s (.worker i) event t ∧ t ≠ s := by
  have runnable : ∃ i, s.Enabled (.worker i) := by
    by_cases free : s.Free
    · exact ⟨⟨0, checked.nonempty⟩, .inr free⟩
    · apply Classical.byContradiction
      intro blocked
      apply free
      intro i held
      exact blocked ⟨i, .inl (by rw [held]; decide)⟩
  obtain ⟨i, enabled⟩ := runnable
  obtain ⟨event, t, step⟩ := checked.step permitted before (.worker i)
  exact ⟨i, event, t, step, step.progress enabled⟩

end Silver.Packages.ProtectedObjects.StaticTasks
