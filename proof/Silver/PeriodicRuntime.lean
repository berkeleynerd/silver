module

public import Silver.PeriodicHistory

@[expose] public section

/-! The compiled absolute wait uses the runtime's own internal sample
and effective deadline. Only the sample order and the selected OS timeout
semantics are external premises. Agreement with the source expiration
test follows from the executed arithmetic guard. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarProcedures (World)

variable {n : Nat}

def Event.delay : Event → Bool
  | .wait _ | .submit .. => true
  | _ => false

/-- A delay can have started well before the current scheduling instant.
The internal sample is taken at or after the preceding release and no
later than this observation. At activation the preceding time is the
actual Clock result. No bound on preemption or dispatch latency is used. -/
inductive RuntimeStep (w : Worker n) (p : Program n) (world : World) (s : State n) :
    Pick → Event → State n → Prop
  | regular {pick event t} (step : Step w p world s pick event t) (ordinary : event.delay = false) :
      RuntimeStep w p world s pick event t
  | waiting {prior target sample now} (ready : s.core.phase w.owner = .ready)
      (pending : s.reg = .delaying prior target)
      (order : prior.ticks ≤ sample.ticks ∧ sample.ticks ≤ now.ticks)
      (asleep : now.ticks < effective sample target) :
      RuntimeStep w p world s (.worker now) (.wait target) s
  | returned {prior target sample now} (ready : s.core.phase w.owner = .ready)
      (pending : s.reg = .delaying prior target)
      (order : prior.ticks ≤ sample.ticks ∧ sample.ticks ≤ now.ticks)
      (awake : effective sample target ≤ now.ticks) :
      RuntimeStep w p world s (.worker now) (.submit target now)
        ⟨s.core.update w.owner .waiting s.core.store, .current target⟩

variable {w : Worker n} {p : Program n} {world : World}
  {s t : State n} {pick : Pick} {event : Event}

theorem RuntimeStep.source (observed : RuntimeStep w p world s pick event t)
    (before : Invariant w p s) : Step w p world s pick event t := by
  cases observed with
  | regular step => exact step
  | waiting ready pending _ asleep =>
    exact .wait ready pending (Int.lt_of_lt_of_le asleep (Int.min_le_right _ _))
  | returned ready pending order awake =>
    have valid := before.control
    rw [pending] at valid
    have actual := w.period.runtime valid.2 _ order.1
    exact .submit ready pending (actual.2.2 _ order.2 awake)

/-- The runtime can realize every scheduled observation on the same
nondecreasing time base. An internal sample at the observation instant
suffices for the existential direction; the reverse covers every sample. -/
def Pick.after (choice : Pick) (register : Register) : Prop :=
  ∀ now, choice = .worker now → register.before now

theorem Step.runtime (source : Step w p world s pick event t)
    (before : Invariant w p s) (ordered : pick.after s.reg) :
    RuntimeStep w p world s pick event t := by
  cases timing : event.delay with
  | false => exact .regular source timing
  | true =>
    cases source with
    | @wait now prior deadline ready pending early =>
      have valid := before.control
      have lower := ordered now rfl
      rw [pending] at valid lower
      have old := lower prior rfl
      have target := (w.period.runtime valid.2 now old).1 early
      exact .waiting ready pending ⟨old, Int.le_refl _⟩ (by rwa [target.2])
    | @submit now prior deadline ready pending due =>
      have lower := ordered now rfl
      rw [pending] at lower
      exact .returned (sample := now) ready pending ⟨lower prior rfl, Int.le_refl _⟩
        (Int.le_trans (Int.min_le_right _ _) due)
    | _ => contradiction

def Ordered (choices : List Pick) : Prop :=
  choices.Pairwise fun a b => ∀ now, b = .worker now → a.before now

theorem Step.ordered_tail {choices : List Pick}
    (step : Step w p world s pick event t) (ordered : Ordered (pick :: choices))
    (after : ∀ c ∈ pick :: choices, c.after s.reg) :
    Ordered choices ∧ ∀ c ∈ choices, c.after t.reg := by
  obtain ⟨earlier, later⟩ := List.pairwise_cons.mp ordered
  refine ⟨later, ?_⟩
  intro c member now selected
  exact step.before (after c (List.mem_cons_of_mem _ member) now selected)
    (earlier c member now selected)

theorem initial_after (p : Program n) (choice : Pick) :
    choice.after (initial p).reg := by
  simp [Pick.after, Register.before, initial, Register.reached]

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
