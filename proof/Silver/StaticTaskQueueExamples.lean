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
