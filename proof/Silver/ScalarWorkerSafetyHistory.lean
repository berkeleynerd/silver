module

public import Silver.ScalarWorkerQueue

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open ScalarProcedures (World)

/-- The actual scheduling choices, protected body visits and final state
of a finite execution. The schedule may end at any internal position. -/
inductive Prefix (p : Program) (world : World) : State → List Choice → List Visit → State → Prop
  | empty (s) : Prefix p world s [] [] s
  | next {s pick event t rest visits final}
      (step : Step p world s pick event t)
      (tail : Prefix p world t rest visits final) :
      Prefix p world s (pick :: rest) (event.toList ++ visits) final

/-- The worker projection alternates receives and publications. A receive
supplies exactly one result. Arbitrarily many feeds may intervene. The next
publication must use the checked function result for that very receive. -/
inductive Transfer (p : Program) : Option Int → List Visit → Option Int → Prop
  | empty (pending) : Transfer p pending [] pending
  | feed {pending result visits final} (rest : Transfer p pending visits final) :
      Transfer p pending (⟨.feed, result⟩ :: visits) final
  | take {x} {result : Observation} {visits final} (outputs : result.returned.outputs = [.integer x])
      (rest : Transfer p (some x) visits final) :
      Transfer p none (⟨.take, result⟩ :: visits) final
  | publish {x y result visits final} (value : p.Evaluates x y)
      (rest : Transfer p none visits final) :
      Transfer p (some x) (⟨.publish y, result⟩ :: visits) final

variable {p : Program} {world : World} {s t : State} {pick : Choice} {event : Option Visit}
  {schedule : List Choice} {visits : List Visit}

theorem Step.transfer (step : Step p world s pick event t) (before : Safe p s)
    {final : Option Int} (tail : Transfer p t.worker.pending visits final) :
    Transfer p s.worker.pending (event.toList ++ visits) final := by
  cases step with
  | feed | retain => exact .feed tail
  | service _ due _ outputs =>
    rw [due.1]
    exact .take outputs tail
  | take held _ _ outputs =>
    rw [held]
    exact .take outputs tail
  | publish held =>
    obtain ⟨_, _, value, _⟩ := before.atWorker held
    rw [held]
    exact .publish value tail
  | activateWorker phase | submitTake phase | acquireTake phase | enqueue phase
  | resume phase | copyBack phase | compute phase | assign phase
  | submitPublish phase | acquirePublish phase =>
    rw [phase]
    exact tail
  | _ => exact tail

theorem Program.Checked.run (checked : p.Checked) (permitted : world.Fits)
    (before : Safe p s) (choices : List Choice) :
    ∃ calls final, Prefix p world s choices calls final := by
  induction choices generalizing s with
  | nil => exact ⟨_, _, .empty s⟩
  | cons choice rest ih =>
    obtain ⟨_, _, step⟩ := checked.step permitted before choice
    obtain ⟨_, _, tail⟩ := ih (step.safe checked permitted before).1
    exact ⟨_, _, .next step tail⟩

theorem Prefix.safe (run : Prefix p world s schedule visits t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s) :
    Safe p t ∧
    History p.schema world p.operations s.store (visits.map Visit.request) (visits.map Visit.result) t.store ∧
    Transfer p s.worker.pending visits t.worker.pending := by
  induction run with
  | empty => exact ⟨before, .empty _, .empty _⟩
  | @next s pick event t rest calls final step _ ih =>
    obtain ⟨next, effect⟩ := step.safe checked permitted before
    obtain ⟨safe, history, transfers⟩ := ih next
    refine ⟨safe, ?_, step.transfer before transfers⟩
    cases event with
    | none =>
      change t.store = s.store at effect
      rw [effect] at history
      exact history
    | some visit =>
      obtain ⟨store, action⟩ := effect
      rw [store] at history
      exact .call action history

theorem Prefix.append {u : State} {more : List Choice} {calls : List Visit}
    (run : Prefix p world s schedule visits t) (tail : Prefix p world t more calls u) :
    Prefix p world s (schedule ++ more) (visits ++ calls) u := by
  induction run with
  | empty => exact tail
  | next head _ ih => simpa only [List.cons_append, List.append_assoc] using Prefix.next head (ih tail)

theorem Step.persistent (step : Step p world s pick event t) :
    (s.feeder ≠ .dormant → t.feeder ≠ .dormant) ∧
    (s.worker ≠ .dormant → t.worker ≠ .dormant) ∧
    (s.mainReturned = true → t.mainReturned = true) := by
  cases step <;> simp

theorem Prefix.persistent (run : Prefix p world s schedule visits t) :
    (s.feeder ≠ .dormant → t.feeder ≠ .dormant) ∧
    (s.worker ≠ .dormant → t.worker ≠ .dormant) ∧
    (s.mainReturned = true → t.mainReturned = true) := by
  induction run with
  | empty => exact ⟨id, id, id⟩
  | next step _ ih =>
    exact ⟨fun h => ih.1 (step.persistent.1 h),
      fun h => ih.2.1 (step.persistent.2.1 h), fun h => ih.2.2 (step.persistent.2.2 h)⟩

/-- A peer can write only the result slot for a queued call. Neither local
is modified until the caller itself runs. Once the result is available,
every paused caller position, including the argument snapshot, is stable. -/
theorem Step.privateFrame (step : Step p world s pick event t) (paused : pick ≠ .worker) :
    t.locals = s.locals ∧
    (t.worker = s.worker ∨ s.worker = .queued ∧ ∃ x, t.worker = .completed x) := by
  cases step with
  | service _ due => exact ⟨rfl, .inr ⟨due.1, _, rfl⟩⟩
  | _ => first | exact ⟨rfl, .inl rfl⟩ | contradiction

theorem Prefix.privateFrame (run : Prefix p world s schedule visits t)
    (paused : Choice.worker ∉ schedule) :
    t.locals = s.locals ∧
    (t.worker = s.worker ∨ s.worker = .queued ∧ ∃ x, t.worker = .completed x) := by
  induction run with
  | empty => exact ⟨rfl, .inl rfl⟩
  | next step _ ih =>
    obtain ⟨locals, first⟩ := step.privateFrame (by rintro rfl; exact paused List.mem_cons_self)
    obtain ⟨later, last⟩ := ih (fun member => paused (List.mem_cons_of_mem _ member))
    refine ⟨later.trans locals, ?_⟩
    rcases first with same | ⟨waiting, x, completed⟩
    · rw [← same]
      exact last
    · have stable := last.resolve_right (by simp [completed])
      exact .inr ⟨waiting, x, stable.trans completed⟩

theorem Prefix.delayed (run : Prefix p world s schedule visits t) {x : Int}
    (completed : s.worker = .completed x) (paused : Choice.worker ∉ schedule) :
    t.worker = .completed x ∧ t.locals = s.locals := by
  obtain ⟨locals, kept⟩ := run.privateFrame paused
  exact ⟨(kept.resolve_right (by simp [completed])).trans completed, locals⟩

theorem Step.pausedFeeder (step : Step p world s pick event t)
    (before : Safe p s) (held : s.feeder.Owns) (paused : pick ≠ .feeder) :
    t.feeder = s.feeder ∧ t.store = s.store ∧ event = none := by
  cases step with
  | take phase | publish phase =>
    exact (before.exclusive held (by simp [phase, Worker.Owns])).elim
  | _ => first | exact ⟨rfl, rfl, rfl⟩ | contradiction

theorem Step.pausedWorker (step : Step p world s pick event t)
    (before : Safe p s) (held : s.worker.Owns) (paused : pick ≠ .worker) :
    t.worker = s.worker ∧ t.store = s.store ∧ event = none := by
  cases step with
  | feed phase | retain phase => exact (before.exclusive (.inl phase) held).elim
  | service phase => exact (before.exclusive (.inr (.inl phase)) held).elim
  | _ => first | exact ⟨rfl, rfl, rfl⟩ | contradiction

theorem Prefix.pending_service (run : Prefix p world s schedule visits t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s)
    (held : s.feeder = .servicing) (paused : Choice.feeder ∉ schedule) :
    t.feeder = .servicing ∧ t.worker = .queued ∧ t.store = s.store ∧ visits = [] := by
  induction run with
  | empty => exact ⟨held, (before.service.mp held).1, rfl, rfl⟩
  | next step _ ih =>
    obtain ⟨owner, store, none⟩ := step.pausedFeeder before (.inr (.inl held))
      (by rintro rfl; exact paused List.mem_cons_self)
    obtain ⟨still, queued, frame, noCalls⟩ := ih (step.safe checked permitted before).1
      (owner.trans held) (fun member => paused (List.mem_cons_of_mem _ member))
    exact ⟨still, queued, frame.trans store, by rw [none, noCalls]; rfl⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers
