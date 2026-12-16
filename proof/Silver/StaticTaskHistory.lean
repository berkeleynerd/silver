module

public import Silver.StaticTaskPrefix

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open ScalarProcedures (World)

variable {n : Nat}

/-- Raw finite executions retain the exact order of completed bodies.
An execution may end during activation, at a pending call or inside the lock. -/
inductive Prefix (p : Program n) (world : World) :
    State n → List (Choice n) → List (Visit n) → State n → Prop
  | empty (s) : Prefix p world s [] [] s
  | next {s pick event t rest visits final}
      (step : Step p world s pick event t)
      (tail : Prefix p world t rest visits final) :
      Prefix p world s (pick :: rest) (event.toList ++ visits) final

variable {p : Program n} {world : World} {s t : State n}
variable {choices : List (Choice n)} {visits : List (Visit n)}

theorem Program.Checked.run (checked : p.Checked) (permitted : world.Fits)
    (before : Safe p s) (schedule : List (Choice n)) :
    ∃ calls final, Prefix p world s schedule calls final := by
  induction schedule generalizing s with
  | nil => exact ⟨_, _, .empty s⟩
  | cons choice rest ih =>
    obtain ⟨_, _, step⟩ := checked.step permitted before choice
    obtain ⟨_, _, tail⟩ := ih (step.safe checked permitted before).1
    exact ⟨_, _, .next step tail⟩

/-- Every raw execution uses exactly the previous result as the next
body's incoming frame. Control steps cannot reset the shared object. -/
theorem Prefix.safe (run : Prefix p world s choices visits t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s) :
    Safe p t ∧
    History p.schema world p.operations s.store
      (visits.map fun v => p.request v.worker) (visits.map Visit.result) t.store ∧
    ∀ visit ∈ visits, visit.result.returned.outputs = [] := by
  induction run with
  | empty => exact ⟨before, .empty _, by simp⟩
  | @next s pick event t rest visits final step _ ih =>
    obtain ⟨nextSafe, effect⟩ := step.safe checked permitted before
    obtain ⟨last, history, empty⟩ := ih nextSafe
    cases event with
    | none =>
      change t.store = s.store at effect
      rw [effect] at history
      exact ⟨last, history, empty⟩
    | some v =>
      obtain ⟨store, action, outputs⟩ := effect
      rw [store] at history
      refine ⟨last, .call action history, ?_⟩
      intro visit member
      rcases List.mem_cons.mp member with rfl | later
      · exact outputs
      · exact empty visit later

/-- All workers that have started remain in the loop and Main can return
only once. This holds independently of the order of activations. -/
theorem Prefix.persistent (run : Prefix p world s choices visits t) (i : Fin n) :
    (s.phase i ≠ .dormant → t.phase i ≠ .dormant) ∧
    (s.mainReturned = true → t.mainReturned = true) := by
  induction run with
  | empty => exact ⟨id, id⟩
  | next step _ ih =>
    have prior := (step.control i).2
    exact ⟨fun h => ih.1 (prior.1 h), fun h => ih.2 (prior.2 h)⟩

/-- An owner resumes on exactly the frame where it was paused. A pending
service is as exclusive as an ordinary acquisition. -/
theorem Prefix.owned (run : Prefix p world s choices visits t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s)
    {i : Fin n} (owner : (s.phase i).Owns) (paused : Choice.worker i ∉ choices) :
    t.phase i = s.phase i ∧ t.store = s.store ∧ visits = [] := by
  induction run with
  | empty => exact ⟨rfl, rfl, rfl⟩
  | next step _ ih =>
    obtain ⟨held, same, none⟩ := step.exclusion before owner
      (by rintro rfl; exact paused List.mem_cons_self)
    obtain ⟨kept, store, noCalls⟩ := ih (step.safe checked permitted before).1
      (by rw [held]; exact owner) (fun member => paused (List.mem_cons_of_mem _ member))
    exact ⟨kept.trans held, store.trans same, by rw [none, noCalls]; rfl⟩

theorem Prefix.locked (run : Prefix p world s choices visits t)
    (checked : p.Checked) (permitted : world.Fits) (before : Safe p s)
    {i : Fin n} (owner : s.phase i = .holding) (paused : Choice.worker i ∉ choices) :
    t.phase i = .holding ∧ t.store = s.store ∧ visits = [] := by
  obtain ⟨held, same⟩ := run.owned checked permitted before (.inl owner) paused
  exact ⟨held.trans owner, same⟩

end Silver.Packages.ProtectedObjects.StaticTasks
