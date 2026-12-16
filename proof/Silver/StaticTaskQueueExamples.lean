module

public import Silver.StaticTaskQueueSchedules

@[expose] public section

/-! Witnesses for the schedule relation. A one-bit event can start open,
be signalled while its consumer waits, or stay closed through any schedule.
The source bridge proves arbitrary admitted actions separately. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.QueueExample
open ScalarProcedures (World Return)
open ScalarFunctions (Frame)
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)

def schema (initial : Bool) : StateSchema :=
  [⟨.boolean 1, .boolean, .boolean initial⟩]

def set (value : Bool) : Body :=
  ⟨.procedure ⟨[]⟩, ⟨[], [.boolean 1]⟩, ⟨false, false⟩,
    fun _ frame _ => some (writeCell frame (.boolean 1) (.boolean value), Return.empty)⟩

def program (initial signal : Bool) : Program 2 :=
  ⟨schema initial, [set signal, set false], fun i => i.val + 1, some ⟨2, 1⟩⟩

private theorem action (initial value : Bool) : CheckedAction (schema initial) (set value) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro world _ frame _ args _
    refine ⟨writeCell frame (.boolean 1) (.boolean value), Return.empty, rfl, ?_,
      True.intro, by simp [Return.empty], ?_⟩
    · intro cell member
      cases List.mem_singleton.mp member
      exact True.intro
    · exact ⟨(fun _ _ _ member => nomatch member), by simp [set]⟩
  · intro world frame args out result ran
    cases Option.some.inj ran
    intro cell outside
    exact readCell_write_other (by simpa [set] using outside) _ _
  · intro world _ left right _ _ args _ _ a av b bv first second
    cases Option.some.inj first
    cases Option.some.inj second
    refine ⟨rfl, ?_⟩
    intro cell member
    simp [set, Effects.cells] at member
    subst cell
    rfl
  · simp [Effects.CoveredBy, Effects.Captures, set, schema]
  · intro world frame args out result ran
    cases Option.some.inj ran
    rfl
  · simp [set]

theorem checked (initial signal : Bool) : (program initial signal).Checked := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [program, schema], ?_⟩
    intro cell member
    cases List.mem_singleton.mp member
    exact ⟨Nat.one_ne_zero, True.intro, True.intro, True.intro⟩
  · intro id body found
    obtain ⟨lo, hi⟩ := lookupRoutine_before found
    change id ≤ 2 at hi
    have oneOrTwo : id = 1 ∨ id = 2 := by omega
    rcases oneOrTwo with rfl | rfl
    · cases Option.some.inj found
      exact action initial signal
    · cases Option.some.inj found
      exact action initial false
  · intro i
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl | rfl
    · exact ⟨set signal, rfl, rfl⟩
    · exact ⟨set false, rfl, rfl⟩
  · intro b present
    cases Option.some.inj present
    exact ⟨initial, List.mem_cons_self⟩
  · intro i j one two
    simp [program, Program.Entry] at one two
    omega
  · exact ⟨0, by simp [program, Program.Entry]⟩

private theorem wrote {initial signal value : Bool} {world : World} {before : Frame}
    {result : Observation} {i : Fin 2}
    (ran : ActionAt (schema initial) world (program initial signal).operations before
      ((program initial signal).request i) result)
    (found : lookupRoutine (program initial signal).operations
      ((program initial signal).target i) = some (set value)) :
    result.store.booleans 1 = value := by
  obtain ⟨body, selected, actual, _⟩ := ran.performed
  cases Option.some.inj (selected.symm.trans found)
  cases result
  cases Option.some.inj actual
  rfl

theorem open_first :
    let p := program true false
    ∃ result, Prefix p World.static p.initial (firstFour 1) [⟨1, result⟩]
      (p.initial.update 1 .ready result.store) :=
  (checked true false).first_visit World.static_fits
    (by simp [Program.Open, program]; rfl)

/-- The producer sets the bit, the waiting entry clears it, and the
object is free with both tasks at their loop heads. -/
theorem handoff :
    let p := program false true
    ∃ sent taken final,
      Prefix p World.static p.initial (firstFour 1 ++ firstFour 0 ++ [.worker 0])
        [⟨0, sent⟩, ⟨1, taken⟩] final ∧
      sent.store.booleans 1 = true ∧ final.store.booleans 1 = false ∧
      final.phase 0 = .ready ∧ final.phase 1 = .ready ∧ final.Free ∧ final.queue = [] := by
  have valid := checked false true
  obtain ⟨sent, ran⟩ := execute_action valid.valid World.static_fits valid.actions
    valid.initial.fits (valid.typed 0)
  have raised := wrote (i := 0) (value := true) ran rfl
  obtain ⟨taken, final, run, consumed, store, ready⟩ := valid.signal (i := 0) (j := 1)
    World.static_fits (by simp [Program.Open, program]; decide) (by simp [Program.Entry, program])
    ran (by simp [Program.Open, program, raised])
  refine ⟨sent, taken, final, run, raised, ?_, ready⟩
  rw [store]
  exact wrote (i := 1) (value := false) consumed rfl

/-- A complete partition can keep running after the consumer queues
without any guarantee that the producer eventually signals it. -/
theorem never_opens :
    let p := program false false
    ∃ waiting, Prefix p World.static p.initial (firstFour 1) [] waiting ∧
      ∀ schedule, ∃ visits final, Prefix p World.static waiting schedule visits final ∧
        final.phase 1 = .queued ∧ ¬p.Open 1 final.store ∧ ∀ v ∈ visits, v.worker ≠ 1 := by
  let p := program false false
  have closed : ¬p.Open 1 p.initial.store := by simp [p, Program.Open, program]; decide
  have queued := Program.first_queued (world := World.static) closed
  have valid := checked false false
  have safe := (queued.safe valid World.static_fits valid.initial).1
  refine ⟨_, queued, ?_⟩
  intro schedule
  obtain ⟨visits, final, run⟩ := valid.run World.static_fits safe schedule
  refine ⟨visits, final, run, run.closed_wait valid World.static_fits safe
    (by simp [State.update]) closed ?_⟩
  intro k before result _ action
  have same : result.store.booleans 1 = false := by
    apply wrote action
    have split : k = 0 ∨ k = 1 := by omega
    rcases split with rfl | rfl <;> rfl
  simp [Program.Open, program, same]

end Silver.Packages.ProtectedObjects.StaticTasks.QueueExample

namespace Silver.Packages.ProtectedObjects.StaticTasks
open ScalarProcedures (World Return)
open ScalarFunctions (Frame)
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)

/-- Logical readiness after service does not execute the caller's next
iteration. A later scheduler choice is necessary even if the object
has become free. Other workers can complete more actions meanwhile. -/
theorem Prefix.ready_paused {n : Nat} {p : Program n} {world s choices visits t} {j : Fin n}
    (run : Prefix p world s choices visits t) (ready : s.phase j = .ready)
    (paused : Choice.worker j ∉ choices) :
    t.phase j = .ready ∧ ∀ visit ∈ visits, visit.worker ≠ j := by
  induction run with
  | empty => exact ⟨ready, by simp⟩
  | @next s pick event t rest calls final step _ ih =>
    have other : pick ≠ .worker j := by rintro rfl; exact paused List.mem_cons_self
    have unchanged := ((step.control j).1 other).resolve_right (by simp [ready])
    obtain ⟨still, quiet⟩ := ih (unchanged.trans ready) (fun h => paused (List.mem_cons_of_mem _ h))
    cases event with
    | none => exact ⟨still, quiet⟩
    | some v =>
      refine ⟨still, ?_⟩
      intro seen member
      rcases List.mem_cons.mp member with rfl | later
      · intro same
        rcases step.completed.2 with direct | ⟨_, _, _, _, queued, _⟩
        · exact other (direct.1.trans (congrArg Choice.worker same))
        · simp [same, ready] at queued
      · exact quiet seen later

/-- The service step abstracts finishing the entry body, unlocking and
making the caller ready. The producer can run for any finite interval
before the consumer resumes and submits a fresh call. -/
theorem QueueExample.delayed (delay : Nat) :
    let p := QueueExample.program false true
    ∃ sent taken awake later final,
      Prefix p World.static p.initial (firstFour 1 ++ firstFour 0 ++ [.worker 0])
        [⟨0, sent⟩, ⟨1, taken⟩] awake ∧
      awake.Free ∧ awake.phase 1 = .ready ∧
      Prefix p World.static awake (List.replicate delay (.worker 0)) later final ∧
      (∀ visit ∈ later, visit.worker ≠ 1) ∧ final.phase 1 = .ready ∧
      Step p World.static final (.worker 1) none (final.update 1 .waiting final.store) := by
  obtain ⟨sent, taken, awake, first, _, _, _, ready, free, _⟩ := QueueExample.handoff
  have valid := QueueExample.checked false true
  have safe := (first.safe valid World.static_fits valid.initial).1
  obtain ⟨later, final, run⟩ := valid.run World.static_fits safe (List.replicate delay (.worker 0))
  have paused : Choice.worker (1 : Fin 2) ∉ List.replicate delay (.worker 0) := by simp
  obtain ⟨still, absent⟩ := run.ready_paused ready paused
  exact ⟨sent, taken, awake, later, final, first, free, ready, run, absent, still, .submit still⟩

namespace MailboxExample

/-- A constrained Integer precedes the Boolean guard. The Boolean occupies
cell 2 in declaration order even though it is the first Boolean. -/
def schema : StateSchema :=
  [⟨.integer 1, .integer ⟨0, 100⟩, .integer 0⟩, ⟨.boolean 2, .boolean, .boolean false⟩]

def value (send : Bool) (f : Frame) : Int :=
  if send then (if f.booleans 2 then f.integers 1 else 42)
  else if 0 < f.integers 1 then f.integers 1 - 1 else f.integers 1

def transfer (send : Bool) (f : Frame) : Frame :=
  writeCell (writeCell f (.integer 1) (.integer (value send f))) (.boolean 2) (.boolean send)

def action (send : Bool) : Body :=
  ⟨.procedure ⟨[]⟩,
    ⟨[if send then .boolean 2 else .integer 1], [.integer 1, .boolean 2]⟩, ⟨false, false⟩,
    fun _ frame _ => some (transfer send frame, Return.empty)⟩

def program : Program 2 :=
  ⟨schema, [action true, action false], fun i => i.val + 1, some ⟨2, 2⟩⟩

private theorem body (send : Bool) : CheckedAction schema (action send) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro world _ frame fit args _
    refine ⟨transfer send frame, Return.empty, rfl, ?_,
      True.intro, by simp [Return.empty], ?_⟩
    · have bounded : 0 ≤ frame.integers 1 ∧ frame.integers 1 ≤ 100 := fit _ List.mem_cons_self
      intro cell member
      rcases List.mem_cons.mp member with rfl | flag
      · change 0 ≤ value send frame ∧ value send frame ≤ 100
        unfold value
        split <;> split <;> omega
      · cases List.mem_singleton.mp flag
        exact True.intro
    · exact ⟨(fun _ _ _ member => nomatch member), by simp [action]⟩
  · intro world frame args out result ran
    cases Option.some.inj ran
    intro cell outside
    simp [action] at outside
    unfold transfer
    rw [readCell_write_other outside.2, readCell_write_other outside.1]
  · intro world _ left right _ _ args _ same a av b bv first second
    cases Option.some.inj first
    cases Option.some.inj second
    refine ⟨rfl, ?_⟩
    have number : right.integers 1 = left.integers 1 :=
      ScalarFunctions.Value.integer.inj (same (.integer 1) (by simp [action, Effects.cells]))
    have guard : right.booleans 2 = left.booleans 2 :=
      ScalarFunctions.Value.boolean.inj (same (.boolean 2) (by simp [action, Effects.cells]))
    unfold transfer value
    rw [number, guard]
    exact (same.write _ _).write _ _
  · cases send <;> simp [Effects.CoveredBy, Effects.Captures, action, schema] <;> grind
  · intro world frame args out result ran
    cases Option.some.inj ran
    rfl
  · simp [action]

theorem checked : program.Checked := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by simp [program, schema], ?_⟩
    intro cell member
    rcases List.mem_cons.mp member with rfl | flag
    · exact ⟨Nat.one_ne_zero, True.intro,
        ⟨by decide, by decide⟩, show (⟨0, 100⟩ : Integer.Interval).Contains 0 from by decide⟩
    · cases List.mem_singleton.mp flag
      exact ⟨by decide, True.intro, True.intro, True.intro⟩
  · intro id code found
    obtain ⟨lo, hi⟩ := lookupRoutine_before found
    change id ≤ 2 at hi
    have split : id = 1 ∨ id = 2 := by omega
    rcases split with rfl | rfl
    · cases Option.some.inj found
      exact body true
    · cases Option.some.inj found
      exact body false
  · intro i
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl | rfl
    · exact ⟨action true, rfl, rfl⟩
    · exact ⟨action false, rfl, rfl⟩
  · intro b present
    cases Option.some.inj present
    exact ⟨false, by simp [program, schema]⟩
  · intro i j first second
    simp [program, Program.Entry] at first second
    omega
  · exact ⟨0, by simp [program, Program.Entry]⟩

private theorem result_frame {i : Fin 2} {world : World} {before : Frame}
    {result : Observation} {send : Bool}
    (ran : ActionAt schema world program.operations before (program.request i) result)
    (found : lookupRoutine program.operations (program.target i) = some (action send)) :
    result.store = transfer send before := by
  obtain ⟨code, selected, actual, _⟩ := ran.performed
  cases Option.some.inj (selected.symm.trans found)
  exact (congrArg Prod.fst (Option.some.inj actual)).symm

/-- The producer sends 42 when the mailbox is empty. The service uses
that poststore, executes the guarded decrement and empties the mailbox. -/
theorem handoff :
    ∃ sent taken final,
      Prefix program World.static program.initial (firstFour 1 ++ firstFour 0 ++ [.worker 0])
        [⟨0, sent⟩, ⟨1, taken⟩] final ∧
      sent.store.integers 1 = 42 ∧ sent.store.booleans 2 = true ∧
      final.store.integers 1 = 41 ∧ final.store.booleans 2 = false ∧
      final.Free ∧ final.queue = [] := by
  obtain ⟨sent, ran⟩ := execute_action checked.valid World.static_fits checked.actions
    checked.initial.fits (checked.typed 0)
  have signal := result_frame (i := 0) (send := true) ran rfl
  have opened : sent.store.booleans 2 = true := by rw [signal]; rfl
  obtain ⟨taken, final, run, read, store, _, _, free⟩ := checked.signal (i := 0) (j := 1)
    World.static_fits (by simp [Program.Open, program]; decide) (by simp [Program.Entry, program])
    ran (by simp [Program.Open, program, opened])
  have consumed := result_frame (i := 1) (send := false) read rfl
  refine ⟨sent, taken, final, run, ?_, opened, ?_, ?_, free⟩
  · rw [signal]
    rfl
  · rw [store, consumed, signal]
    rfl
  · rw [store, consumed]
    rfl

end MailboxExample
end Silver.Packages.ProtectedObjects.StaticTasks
