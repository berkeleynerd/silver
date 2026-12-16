module

public import Silver.StaticTaskHistory

@[expose] public section

/-! Waiting for the mutex and waiting on the entry are distinct. There is
no queue-length test in a raw transition. The bound follows from the caller
graph and the phase of each worker. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks
open ScalarFunctions (Frame)
open ScalarProcedures (World)

variable {n : Nat} {p : Program n} {world : World} {s t : State n} {i j : Fin n}
  {pick : Choice n} {event : Option (Visit n)} {visit : Visit n}
  {choices : List (Choice n)} {visits : List (Visit n)}

def State.queue (s : State n) : List (Fin n) :=
  (List.finRange n).filter fun k => decide (s.phase k = .queued)

theorem State.mem_queue : i ∈ s.queue ↔ s.phase i = .queued := by
  simp [State.queue, List.mem_finRange]

theorem Safe.queue_bound (safe : Safe p s) (checked : p.Checked) : s.queue.length ≤ 1 := by
  by_cases empty : s.queue = []
  · simp [empty]
  obtain ⟨k, member⟩ := List.exists_mem_of_ne_nil _ empty
  have noDup : s.queue.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  change s.queue.length ≤ [k].length
  apply noDup.length_le_of_subset
  intro l present
  exact List.mem_singleton.mpr
    (safe.queue_unique checked (State.mem_queue.mp present) (State.mem_queue.mp member))

/-- A failed barrier test is an actual transition to a one-element
queue. No run of the body occurs and the caller gives up the lock. -/
theorem Step.closed_call (step : Step p world s (.worker i) event t)
    (checked : p.Checked) (permitted : world.Fits) (safe : Safe p s)
    (held : s.phase i = .holding) (closed : ¬p.Open i s.store) :
    s.queue = [] ∧ t.queue = [i] ∧ t.Free ∧ t.store = s.store ∧ event = none := by
  have bound := (step.safe checked permitted safe).1.queue_bound checked
  have empty := safe.queue_empty checked held (Program.closed closed)
  cases step with
  | activate start | submit start | wait start | acquire start
  | blocked start | service start => simp [held] at start
  | release _ opened | retain _ opened => exact (closed opened).elim
  | enqueue =>
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr (fun j member => empty j (State.mem_queue.mp member)),
      ?_, ?_, rfl, rfl⟩
    · have one : i ∈ (s.update i .queued s.store).queue :=
        State.mem_queue.mpr (by simp [State.update])
      generalize (s.update i .queued s.store).queue = q at bound one ⊢
      cases q with
      | nil => contradiction
      | cons k rest =>
        have short : rest = [] := List.length_eq_zero_iff.mp (by rw [List.length_cons] at bound; omega)
        subst rest
        exact congrArg (fun a => [a]) (List.mem_singleton.mp one).symm
    · intro k owns
      simp only [State.update] at owns
      split at owns
      · simp [Phase.Owns] at owns
      exact ‹k ≠ i› (safe.exclusive k i owns (.inl held))

/-- A free singleton has already serviced every eligible queued call. -/
theorem Safe.free_closed (safe : Safe p s) (free : s.Free) (waiting : i ∈ s.queue) :
    ¬p.Open i s.store := by
  intro opened
  obtain ⟨k, held⟩ := safe.service.mpr ⟨i, State.mem_queue.mp waiting, opened⟩
  exact free k (.inr held)

/-- Procedure-only tasks never enter either new phase. -/
theorem Safe.procedures (safe : Safe p s) (ordinary : p.barrier = none) (i : Fin n) :
    s.phase i ≠ .queued ∧ s.phase i ≠ .servicing := by
  have empty (j : Fin n) (queued : s.phase j = .queued) : False := by
    obtain ⟨_, barrier, _⟩ := safe.queued j queued
    simp [ordinary] at barrier
  refine ⟨empty i, ?_⟩
  intro servicing
  obtain ⟨j, queued, _⟩ := safe.service.mp ⟨i, servicing⟩
  exact empty j queued

/-- Selection of the sole entry caller is disabled while it is queued.
Its pending call can only finish inside somebody else's protected action. -/
theorem Step.queued (step : Step p world s (.worker i) event t) (waiting : s.phase i = .queued) :
    ¬s.Enabled (.worker i) ∧ t = s ∧ event = none := by
  refine ⟨fun enabled => enabled.1 waiting, ?_⟩
  cases step with
  | blocked => exact ⟨rfl, rfl⟩
  | activate start | submit start | wait start | acquire start | enqueue start
  | release start | retain start | service start => simp [waiting] at start

/-- The frame on a successful body transfer is open for this logical
caller. A direct return is possible only after the poststore barrier test.
A queue service is owned by a distinct task and wakes both participants. -/
def State.Completed (s : State n) (p : Program n) (pick : Choice n) (caller : Fin n)
    (t : State n) : Prop :=
  p.Open caller s.store ∧
    ((pick = .worker caller ∧ s.phase caller = .holding ∧
      ((¬s.Due p t.store ∧ t.phase caller = .ready) ∨
       (s.Due p t.store ∧ t.phase caller = .servicing))) ∨
     ∃ owner, pick = .worker owner ∧ owner ≠ caller ∧ s.phase owner = .servicing ∧
       s.phase caller = .queued ∧ t.phase caller = .ready ∧ t.phase owner = .ready)

theorem Step.completed (step : Step p world s pick (some visit) t) :
    s.Completed p pick visit.worker t := by
  cases step with
  | release held opened _ _ clear =>
    exact ⟨opened, .inl ⟨rfl, held, .inl ⟨clear, by simp [State.update]⟩⟩⟩
  | retain held opened _ _ due =>
    exact ⟨opened, .inl ⟨rfl, held, .inr ⟨due, by simp [State.update]⟩⟩⟩
  | @service i j _ _ held queued opened =>
    have distinct : i ≠ j := by rintro rfl; simp [held] at queued
    exact ⟨opened, .inr ⟨i, rfl, distinct, held, queued,
      by simp [State.update, Ne.symm distinct], by simp [State.update]⟩⟩

/-- Opening a pending call forces service before the owner can let go
of the singleton. This test uses the *updated* store. -/
theorem Step.opens_waiter (step : Step p world s (.worker i) event t)
    (checked : p.Checked) (safe : Safe p s)
    (held : s.phase i = .holding) (waiting : s.phase j = .queued)
    (opened : p.Open j t.store) :
    ∃ result, event = some ⟨i, result⟩ ∧ t.store = result.store ∧
      t.phase i = .servicing ∧ t.phase j = .queued ∧ ¬t.Free := by
  have other : j ≠ i := by rintro rfl; simp [held] at waiting
  cases step with
  | activate start | submit start | wait start | acquire start
  | blocked start | service start => simp [held] at start
  | enqueue _ closed =>
    exact (safe.queue_empty checked held (Program.closed closed) j waiting).elim
  | release _ _ _ _ clear => exact (clear ⟨j, waiting, opened⟩).elim
  | @retain _ _ result =>
    refine ⟨result, rfl, rfl, by simp [State.update], by simp [State.update, other, waiting], ?_⟩
    exact fun free => free i (.inr (by simp [State.update]))

/-- The next choice of a servicing owner must finish exactly the pending
entry on its current frame. There is no new lock acquisition, submission
or scheduling of the queued worker in this transition. -/
theorem Step.mandatory (step : Step p world s (.worker i) event t)
    (checked : p.Checked) (permitted : world.Fits) (safe : Safe p s)
    (held : s.phase i = .servicing) (waiting : s.phase j = .queued) :
    ∃ result, event = some ⟨j, result⟩ ∧ p.Open j s.store ∧
      ActionAt p.schema world p.operations s.store (p.request j) result ∧
      t.store = result.store ∧ t.phase i = .ready ∧ t.phase j = .ready ∧
      t.Free ∧ t.queue = [] := by
  have effect := (step.safe checked permitted safe).2
  cases step with
  | activate start | submit start | wait start | acquire start | enqueue start
  | blocked start | release start | retain start => simp [held] at start
  | @service _ k _ result _ queued opened =>
    have same := safe.queue_unique checked waiting queued
    subst k
    have distinct : j ≠ i := by rintro rfl; simp [held] at waiting
    refine ⟨result, rfl, opened, effect.2.1, rfl, by simp [State.update],
      by simp [State.update, distinct], ?_, ?_⟩
    · intro l owns
      simp only [State.update] at owns
      split at owns
      · simp [Phase.Owns] at owns
      split at owns
      · simp [Phase.Owns] at owns
      exact ‹l ≠ i› (safe.exclusive l i owns (.inr held))
    · apply List.eq_nil_iff_forall_not_mem.mpr
      intro l member
      have pending := State.mem_queue.mp member
      simp only [State.update] at pending
      split at pending
      · contradiction
      split at pending
      · contradiction
      exact ‹l ≠ j› (safe.queue_unique checked pending waiting)

theorem Step.stays_queued (step : Step p world s pick event t)
    (waiting : s.phase j = .queued) (noCall : event.map Visit.worker ≠ some j) :
    t.phase j = .queued := by
  cases step <;> simp [State.update] at noCall ⊢ <;> grind

theorem Prefix.waiting (run : Prefix p world s choices visits t)
    (empty : visits = []) (queued : s.phase j = .queued) :
    t.phase j = .queued := by
  induction run with
  | empty => exact queued
  | @next s pick event t rest calls final step _ ih =>
    cases event with
    | none => exact ih empty (step.stays_queued queued (by simp))
    | some => contradiction

/-- Service cannot be skipped by switching away from its owner for an
arbitrarily long time. Both the caller and the poststore persist until
that owner runs again. -/
theorem Prefix.pending_service (run : Prefix p world s choices visits t)
    (checked : p.Checked) (permitted : world.Fits) (safe : Safe p s)
    (held : s.phase i = .servicing) (waiting : s.phase j = .queued)
    (paused : Choice.worker i ∉ choices) :
    t.phase i = .servicing ∧ t.phase j = .queued ∧ t.store = s.store ∧ visits = [] := by
  obtain ⟨owner, frame, empty⟩ := run.owned checked permitted safe (.inr held) paused
  exact ⟨owner.trans held, run.waiting empty waiting, frame, empty⟩

end Silver.Packages.ProtectedObjects.StaticTasks
