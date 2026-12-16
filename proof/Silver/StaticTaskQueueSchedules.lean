module

public import Silver.StaticTaskQueue

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open ScalarProcedures (World)
open ScalarFunctions (Frame)

variable {n : Nat} {p : Program n} {world : World} {s t : State n} {i j : Fin n}
  {choices : List (Choice n)} {visits : List (Visit n)}

private theorem State.replace (s : State n) (i : Fin n) (a b : Phase) (f g : Frame) :
    (s.update i a f).update i b g = s.update i b g := by
  simp only [State.update]
  congr 1
  funext j
  split <;> simp_all

private theorem Prefix.thenStep {pick : Choice n} {event : Option (Visit n)} {u : State n}
    (run : Prefix p world s choices visits t) (step : Step p world t pick event u) :
    Prefix p world s (choices ++ [pick]) (visits ++ event.toList) u := by
  induction run with
  | empty => simpa using Prefix.next step (.empty _)
  | next head _ ih => simpa only [List.cons_append, List.append_assoc] using Prefix.next head (ih step)

private theorem Prefix.append {u : State n} {more : List (Choice n)} {calls : List (Visit n)}
    (run : Prefix p world s choices visits t) (tail : Prefix p world t more calls u) :
    Prefix p world s (choices ++ more) (visits ++ calls) u := by
  induction run with
  | empty => exact tail
  | next head _ ih => simpa only [List.cons_append, List.append_assoc] using Prefix.next head (ih tail)

private theorem acquire_first (start : s.phase i = .dormant) (free : s.Free) :
    Prefix p world s [.worker i, .worker i, .worker i] [] (s.update i .holding s.store) := by
  let ready := s.update i .ready s.store
  let pending := ready.update i .waiting ready.store
  have a : Step p world s (.worker i) none ready := .activate start
  have b : Step p world ready (.worker i) none pending := .submit (by simp [ready, State.update])
  have unlocked : pending.Free := by
    intro k
    by_cases same : k = i
    · simp [pending, same, State.update, Phase.Owns]
    · simpa [pending, ready, State.update, same] using free k
  have c : Step p world pending (.worker i) none (pending.update i .holding pending.store) :=
    .acquire (by simp [pending, State.update]) unlocked
  have run := Prefix.next a (.next b (.next c (.empty _)))
  simp only [pending, ready, State.replace] at run
  exact run

def firstFour (i : Fin n) : List (Choice n) :=
  [.worker i, .worker i, .worker i, .worker i]

/-- No peer has to activate first. A closed call queues without running a
body, resetting data, advancing the loop, or consuming a second slot. -/
theorem Program.first_queued (closed : ¬p.Open i p.initial.store) :
    Prefix p world p.initial (firstFour i) [] (p.initial.update i .queued p.initial.store) := by
  have prior := acquire_first (p := p) (world := world) (s := p.initial) (i := i)
    rfl (by simp [State.Free, Program.initial, Phase.Owns])
  have step := Step.enqueue (p := p) (world := world)
    (s := p.initial.update i .holding p.initial.store) (i := i)
    (by simp [State.update]) closed
  have run := prior.thenStep step
  rw [State.replace] at run
  exact run

/-- A procedure, or an initially open entry, completes in isolation on
its fourth selection. Existing procedure-only workers satisfy this with
no additional program condition. -/
theorem Program.Checked.first_visit (checked : p.Checked) (permitted : world.Fits)
    (opened : p.Open i p.initial.store) :
    ∃ result, Prefix p world p.initial (firstFour i) [⟨i, result⟩]
      (p.initial.update i .ready result.store) := by
  have prior := acquire_first (p := p) (world := world) (s := p.initial) (i := i)
    rfl (by simp [State.Free, Program.initial, Phase.Owns])
  obtain ⟨result, action⟩ :=
    execute_action checked.valid permitted checked.actions checked.initial.fits (checked.typed i)
  obtain ⟨body, found, _, dispatched, _⟩ := action.performed
  have step := Step.release (p := p) (world := world) (i := i) (body := body)
    (s := p.initial.update i .holding p.initial.store) (result := result)
    (by simp [State.update]) opened found dispatched
    (by rintro ⟨k, pending, _⟩; simp [State.update, Program.initial] at pending; split at pending <;> contradiction)
  have run := prior.thenStep step
  rw [State.replace] at run
  exact ⟨result, run⟩

/-- A concrete nine-choice schedule from elaboration. The consumer queues
during activation. A producer whose first action opens the barrier must
execute the consumer's body on that very result before releasing the lock. -/
theorem Program.Checked.signal (checked : p.Checked) (permitted : world.Fits)
    (closed : ¬p.Open j p.initial.store) (ordinary : ¬p.Entry i)
    {signal : Observation}
    (sent : ActionAt p.schema world p.operations p.initial.store (p.request i) signal)
    (opened : p.Open j signal.store) :
    ∃ received final,
      Prefix p world p.initial (firstFour j ++ firstFour i ++ [.worker i])
        [⟨i, signal⟩, ⟨j, received⟩] final ∧
      ActionAt p.schema world p.operations signal.store (p.request j) received ∧
      final.store = received.store ∧ final.phase i = .ready ∧ final.phase j = .ready ∧
      final.Free ∧ final.queue = [] := by
  have different : i ≠ j := fun h => ordinary (h ▸ Program.closed closed)
  let waiting := p.initial.update j .queued p.initial.store
  have queued : Prefix p world p.initial (firstFour j) [] waiting := Program.first_queued closed
  have free : waiting.Free := by
    intro k
    by_cases same : k = j <;> simp [waiting, same, Program.initial, State.update, Phase.Owns]
  have dormant : waiting.phase i = .dormant := by
    simp [waiting, State.update, different, Program.initial]
  let held := waiting.update i .holding waiting.store
  have acquired := queued.append (acquire_first dormant free)
  obtain ⟨body, found, _, ran, _⟩ := sent.performed
  have pending : held.phase j = .queued := by
    simp [held, waiting, State.update, Ne.symm different]
  let due := held.update i .servicing signal.store
  have retain : Step p world held (.worker i) (some ⟨i, signal⟩) due :=
    .retain (by simp [held, State.update]) (fun b present target => (ordinary ⟨b, present, target⟩).elim)
      found ran ⟨j, pending, opened⟩
  have first : Prefix p world p.initial (firstFour j ++ firstFour i) [⟨i, signal⟩] due :=
    acquired.thenStep retain
  have safe := (first.safe checked permitted checked.initial).1
  obtain ⟨event, final, step⟩ := checked.step permitted safe (.worker i)
  obtain ⟨received, same, _, action, endState⟩ := step.mandatory checked permitted safe
    (j := j) (by simp [due, State.update]) (by simpa [due, State.update, Ne.symm different] using pending)
  subst event
  exact ⟨received, final, first.thenStep step, action, endState⟩

/-- This includes a barrier kept false by arbitrary control flow in the
producer. The premise concerns actual action effects, with no premise
about how often the producer runs. -/
theorem Prefix.closed_wait (run : Prefix p world s choices visits t)
    (checked : p.Checked) (permitted : world.Fits) (safe : Safe p s)
    (waiting : s.phase j = .queued) (closed : ¬p.Open j s.store)
    (kept : ∀ k before result, ¬p.Open j before →
      ActionAt p.schema world p.operations before (p.request k) result → ¬p.Open j result.store) :
    t.phase j = .queued ∧ ¬p.Open j t.store ∧ ∀ v ∈ visits, v.worker ≠ j := by
  induction run with
  | empty => exact ⟨waiting, closed, by simp⟩
  | @next s pick event t rest calls final step _ ih =>
    obtain ⟨next, effect⟩ := step.safe checked permitted safe
    cases event with
    | none =>
      change t.store = s.store at effect
      exact ih next (step.stays_queued waiting (by simp)) (by rw [effect]; exact closed)
    | some v =>
      have other : v.worker ≠ j := by
        intro eq
        exact closed (eq ▸ step.completed.1)
      obtain ⟨store, action, _⟩ := effect
      obtain ⟨pending, blocked, quiet⟩ := ih next (step.stays_queued waiting (by simp [other]))
        (by rw [store]; exact kept v.worker _ _ closed action)
      refine ⟨pending, blocked, ?_⟩
      intro seen member
      rcases List.mem_cons.mp member with rfl | later
      · exact other
      · exact quiet seen later

end Silver.Packages.ProtectedObjects.StaticTasks
