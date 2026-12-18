module

public import Silver.ScalarWorkerExecution

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open ScalarFunctions (Frame)
open ScalarProcedures (World)

inductive Feeder
  | dormant | ready | waiting | holding | servicing | releasing
  deriving DecidableEq

/-- The caller's result slot is live through the entry call. Only completion
makes its contents visible. The request and candidate are separate local
objects. After copy-back, x records the value this iteration must use.
After assignment, y records the candidate, then the evaluated in argument. -/
inductive Worker
  | dormant | ready | waiting | holding | queued
  | completed (x : Int)
  | resumed (x : Int)
  | computing (x : Int)
  | evaluated (x y : Int)
  | assigned (x y : Int)
  | calling (x y : Int)
  | publishing (x y : Int)
  deriving DecidableEq

def Feeder.Owns (f : Feeder) : Prop :=
  f = .holding ∨ f = .servicing ∨ f = .releasing

def Worker.Owns : Worker → Prop
  | .holding | .publishing _ _ => True
  | _ => False

def Worker.pending : Worker → Option Int
  | .completed x | .resumed x | .computing x | .evaluated x _ |
    .assigned x _ | .calling x _ | .publishing x _ => some x
  | _ => none

def Worker.Fits (p : Program) (locals : ScalarFunctions.State) : Worker → Prop
  | .dormant | .ready | .waiting | .holding | .queued => True
  | .completed x | .resumed x => Integer.InRange x
  | .computing x => Integer.InRange x ∧ locals.integers 1 = x
  | .evaluated x y =>
      Integer.InRange x ∧ locals.integers 1 = x ∧ p.Evaluates x y ∧ Integer.InRange y
  | .assigned x y | .calling x y | .publishing x y =>
      Integer.InRange x ∧ locals.integers 1 = x ∧ p.Evaluates x y ∧ Integer.InRange y ∧
        locals.integers 2 = y

structure State where
  feeder : Feeder
  worker : Worker
  locals : ScalarFunctions.State
  mainReturned : Bool
  store : Frame

/-- No initial value or range property of the worker's storage is used.
Only the protected cells receive initializer values during elaboration. -/
def Program.initialWith (p : Program) (locals : ScalarFunctions.State) : State :=
  ⟨.dormant, .dormant, locals, false, initialState p.schema⟩

def Program.initial (p : Program) : State :=
  p.initialWith ⟨Bindings.emptyValues, [], true, Integer.emptyStore, Boolean.emptyStore⟩

def State.Active (s : State) : Prop := s.feeder ≠ .dormant ∧ s.worker ≠ .dormant

def State.MainEnabled (s : State) : Prop := s.mainReturned = false ∧ s.Active

def State.Free (s : State) : Prop := ¬s.feeder.Owns ∧ ¬s.worker.Owns

def State.Due (s : State) (p : Program) (store : Frame) : Prop :=
  s.worker = .queued ∧ p.Open store

structure Safe (p : Program) (s : State) : Prop where
  fits : p.schema.Fits s.store
  exclusive : s.feeder.Owns → ¬s.worker.Owns
  activated : s.mainReturned = true → s.Active
  service : s.feeder = .servicing ↔ s.Due p s.store
  initialized : s.worker.Fits p s.locals

/-- The scheduler may choose a worker arbitrarily often while the other
is dormant, queued or paused. The feeder retains the mutex during a forced
rescan and service, and can signal completion before dropping it. The worker
can resume, copy, compute, assign and submit during that interval. The next
acquisition still needs a free object. -/
inductive Step (p : Program) (world : World) (s : State) :
    Choice → Option Visit → State → Prop
  | activateFeeder (start : s.feeder = .dormant) :
      Step p world s .feeder none {s with feeder := .ready}
  | submitFeed (ready : s.feeder = .ready) :
      Step p world s .feeder none {s with feeder := .waiting}
  | waitFeed (pending : s.feeder = .waiting) (busy : ¬s.Free) :
      Step p world s .feeder none s
  | acquireFeed (pending : s.feeder = .waiting) (free : s.Free) :
      Step p world s .feeder none {s with feeder := .holding}
  | feed {result} (held : s.feeder = .holding)
      (ran : p.Dispatch world s.store .feed result) (clear : ¬s.Due p result.store) :
      Step p world s .feeder (some ⟨.feed, result⟩)
        {s with feeder := .ready, store := result.store}
  | retain {result} (held : s.feeder = .holding)
      (ran : p.Dispatch world s.store .feed result) (due : s.Due p result.store) :
      Step p world s .feeder (some ⟨.feed, result⟩)
        {s with feeder := .servicing, store := result.store}
  | service {result x} (held : s.feeder = .servicing) (due : s.Due p s.store)
      (ran : p.Dispatch world s.store .take result) (copied : result.returned.outputs = [.integer x]) :
      Step p world s .feeder (some ⟨.take, result⟩)
        {s with feeder := .releasing, worker := .completed x, store := result.store}
  | unlock (held : s.feeder = .releasing) :
      Step p world s .feeder none {s with feeder := .ready}
  | activateWorker (start : s.worker = .dormant) :
      Step p world s .worker none {s with worker := .ready}
  | submitTake (ready : s.worker = .ready) :
      Step p world s .worker none {s with worker := .waiting}
  | waitTake (pending : s.worker = .waiting) (busy : ¬s.Free) :
      Step p world s .worker none s
  | acquireTake (pending : s.worker = .waiting) (free : s.Free) :
      Step p world s .worker none {s with worker := .holding}
  | enqueue (held : s.worker = .holding) (closed : ¬p.Open s.store) :
      Step p world s .worker none {s with worker := .queued}
  | blocked (waiting : s.worker = .queued) :
      Step p world s .worker none s
  | take {result x} (held : s.worker = .holding) (opened : p.Open s.store)
      (ran : p.Dispatch world s.store .take result) (copied : result.returned.outputs = [.integer x]) :
      Step p world s .worker (some ⟨.take, result⟩)
        {s with worker := .completed x, store := result.store}
  | resume {x} (completed : s.worker = .completed x) :
      Step p world s .worker none {s with worker := .resumed x}
  | copyBack {x locals} (resumed : s.worker = .resumed x)
      (wrote : ScalarProcedures.checkedCopyBack [requestTarget] [.integer x] s.locals = some locals) :
      Step p world s .worker none {s with worker := .computing x, locals}
  | compute {x y} (copied : s.worker = .computing x)
      (ran : p.Evaluates (s.locals.integers 1) y) :
      Step p world s .worker none {s with worker := .evaluated x y}
  | assign {x y locals} (computed : s.worker = .evaluated x y)
      (wrote : candidateTarget.checkedWrite (.integer y) s.locals = some locals) :
      Step p world s .worker none {s with worker := .assigned x y, locals}
  | submitPublish {x y} (ready : s.worker = .assigned x y) :
      Step p world s .worker none {s with worker := .calling x (s.locals.integers 2)}
  | waitPublish {x y} (pending : s.worker = .calling x y) (busy : ¬s.Free) :
      Step p world s .worker none s
  | acquirePublish {x y} (pending : s.worker = .calling x y) (free : s.Free) :
      Step p world s .worker none {s with worker := .publishing x y}
  | publish {x y result} (held : s.worker = .publishing x y)
      (ran : p.Dispatch world s.store (.publish y) result) :
      Step p world s .worker (some ⟨.publish y, result⟩)
        {s with worker := .ready, store := result.store}
  | main (enabled : s.MainEnabled) :
      Step p world s .environment none {s with mainReturned := true}
  | await (blocked : ¬s.MainEnabled) :
      Step p world s .environment none s

variable {p : Program} {world : World} {s : State}

theorem Program.Checked.initialWith (checked : p.Checked) (locals : ScalarFunctions.State) :
    Safe p (p.initialWith locals) :=
  ⟨initialState_fits checked.valid, by simp [Program.initialWith, Feeder.Owns],
    by simp [Program.initialWith], by simp [Program.initialWith, State.Due], True.intro⟩

theorem Program.Checked.initial (checked : p.Checked) : Safe p p.initial := checked.initialWith _

theorem Safe.atWorker (safe : Safe p s) {w : Worker} (position : s.worker = w) :
    w.Fits p s.locals := position ▸ safe.initialized

/-- Each scheduling choice has a successor. Neither raw dispatch nor either
private write has a transition on failure. Totality follows from the checked
bodies and the current initialization and lock invariants. -/
theorem Program.Checked.step (checked : p.Checked) (permitted : world.Fits)
    (safe : Safe p s) (choice : Choice) : ∃ event t, Step p world s choice event t := by
  cases choice with
  | environment =>
    by_cases enabled : s.MainEnabled
    · exact ⟨_, _, .main enabled⟩
    · exact ⟨_, _, .await enabled⟩
  | feeder =>
    cases phase : s.feeder with
    | dormant => exact ⟨_, _, .activateFeeder phase⟩
    | ready => exact ⟨_, _, .submitFeed phase⟩
    | waiting =>
      by_cases free : s.Free
      · exact ⟨_, _, .acquireFeed phase free⟩
      · exact ⟨_, _, .waitFeed phase free⟩
    | holding =>
      obtain ⟨result, ran, _⟩ := checked.dispatch (call := .feed) permitted safe.fits True.intro
      by_cases due : s.Due p result.store
      · exact ⟨_, _, .retain phase ran due⟩
      · exact ⟨_, _, .feed phase ran due⟩
    | servicing =>
      obtain ⟨result, x, ran, outputs⟩ := checked.deliver permitted safe.fits
      exact ⟨_, _, .service phase (safe.service.mp phase) ran outputs⟩
    | releasing => exact ⟨_, _, .unlock phase⟩
  | worker =>
    cases phase : s.worker with
    | dormant => exact ⟨_, _, .activateWorker phase⟩
    | ready => exact ⟨_, _, .submitTake phase⟩
    | waiting =>
      by_cases free : s.Free
      · exact ⟨_, _, .acquireTake phase free⟩
      · exact ⟨_, _, .waitTake phase free⟩
    | holding =>
      by_cases opened : p.Open s.store
      · obtain ⟨result, x, ran, outputs⟩ := checked.deliver permitted safe.fits
        exact ⟨_, _, .take phase opened ran outputs⟩
      · exact ⟨_, _, .enqueue phase opened⟩
    | queued => exact ⟨_, _, .blocked phase⟩
    | completed => exact ⟨_, _, .resume phase⟩
    | resumed => exact ⟨_, _, .copyBack phase (copy_checked s.locals (safe.atWorker phase))⟩
    | computing x =>
      obtain ⟨fit, copied⟩ := safe.atWorker phase
      obtain ⟨y, ran, _⟩ := checked.evaluation fit
      exact ⟨_, _, .compute phase (by rw [copied]; exact ran)⟩
    | evaluated x y =>
      obtain ⟨_, _, _, fit⟩ := safe.atWorker phase
      exact ⟨_, _, .assign phase (assign_checked s.locals fit)⟩
    | assigned => exact ⟨_, _, .submitPublish phase⟩
    | calling =>
      by_cases free : s.Free
      · exact ⟨_, _, .acquirePublish phase free⟩
      · exact ⟨_, _, .waitPublish phase free⟩
    | publishing x y =>
      obtain ⟨_, _, _, fit, _⟩ := safe.atWorker phase
      obtain ⟨result, ran, _⟩ := checked.dispatch (call := .publish y) permitted safe.fits fit
      exact ⟨_, _, .publish phase ran⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers
