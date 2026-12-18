module

public import Silver.PeriodicSafety

@[expose] public section
noncomputable section

/-! The five expression checks are distinct even when they occur on a
single line. Clock initialization and delay add synchronized input duties.
Protected obligations keep the same component and action inventory. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected (Finished finished)
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle}
  {r : OriginalPrefix ctx sources} {n : Nat}

inductive RangeSite
  | milliseconds | marginMinus | seconds | periodMinus | addition
  deriving DecidableEq, Repr

def rangeSites : List RangeSite :=
  [.milliseconds, .marginMinus, .seconds, .periodMinus, .addition]

theorem occurs_once (site : RangeSite) : rangeSites.count site = 1 := by
  cases site <;> decide

/-- Numeric tests use only the parsed constant, known target limits and
the guard's operands. They have no dependency on a clock observation. -/
def RangeSite.condition (p : Period) : RangeSite → Bool
  | .milliseconds => decide (Integer.InRange p.ms ∧
      Periodic.milliseconds p.ms = some p.span)
  | .seconds => decide (Integer.InRange 15811200 ∧ Periodic.seconds 15811200 = some reserve)
  | .marginMinus => decide (timeLast.minus reserve = some cutoff)
  | .periodMinus => (cutoff.minus p.span).isSome
  | .addition => decide (0 < p.span.ticks ∧ horizon ≤ lastTick)

def RangeSite.Valid (p : Period) : RangeSite → Prop
  | .milliseconds => Integer.InRange p.ms ∧ Periodic.milliseconds p.ms = some p.span ∧
      p.span.ticks = (p.ms : Int) * 1000000
  | .seconds => Integer.InRange 15811200 ∧ Periodic.seconds 15811200 = some reserve ∧
      reserve.ticks = 15811200 * 1000000000
  | .marginMinus => timeLast.minus reserve = some cutoff ∧ cutoff.ticks = lastTick - margin
  | .periodMinus => ∃ threshold, cutoff.minus p.span = some threshold ∧
      threshold.ticks = horizon - p.span.ticks
  | .addition => ∀ next : Time, next.ticks ≤ horizon - p.span.ticks →
      ∃ deadline, next.plus p.span = some deadline ∧
        advance next p.span = some (.arm deadline) ∧ deadline.ticks ≤ horizon

theorem arithmetic (p : Period) (site : RangeSite) :
    site.condition p = true ∧ site.Valid p := by
  cases site with
  | milliseconds =>
    have bounds := p.valid
    have valid : Integer.InRange p.ms := by
      unfold PositiveMS at bounds
      unfold Integer.InRange Integer.minValue Integer.maxValue
      omega
    exact ⟨decide_eq_true ⟨valid, p.converted⟩, valid, p.converted, rfl⟩
  | seconds =>
    have fixed : RangeSite.condition p .seconds = true := by
      change decide (Integer.InRange 15811200 ∧ Periodic.seconds 15811200 = some reserve) = true
      decide
    exact ⟨fixed, by decide, guard_constants.1, by decide⟩
  | marginMinus => exact ⟨decide_eq_true guard_constants.2, guard_constants.2, rfl⟩
  | periodMinus =>
    have fits := (positive_span cutoff p.span p.bounds.1).1
    exact ⟨(Time.domain _).mpr fits, ⟨_, fits⟩, Time.exact.mpr rfl, rfl⟩
  | addition =>
    refine ⟨decide_eq_true ⟨p.bounds.1, by decide⟩, ?_⟩
    intro next passes
    let deadline : Time := ⟨_, (positive_span next _ p.bounds.1).2 passes⟩
    have bounded : deadline.ticks ≤ horizon := by dsimp only [deadline]; omega
    exact ⟨deadline, Time.exact.mpr rfl, (p.arm_iff ..).mpr ⟨rfl, bounded⟩, bounded⟩

/-- An armed delay, a wait and a failed guard all preserve the ready
phase of the projection. The only other ready successor submits a call. -/
def successors : Phase → List Phase
  | .dormant => [.ready]
  | .ready => [.ready, .waiting]
  | .waiting => [.waiting, .holding]
  | .holding => [.ready, .servicing]
  | .servicing => [.ready]
  | .queued => []

def closedLoop : Bool :=
  [Phase.ready, .waiting, .holding, .servicing].all fun phase =>
    !(successors phase).isEmpty && (successors phase).all fun next =>
      decide (next ∈ [Phase.ready, .waiting, .holding, .servicing])

theorem worker_step {w : Worker n} {p : Program n} {world s now event t}
    (step : Step w p world s (.worker w.owner now) event t) :
    t.core.phase w.owner ∈ successors (s.core.phase w.owner) := by
  cases step with
  | start phase | arm phase | wait phase | exhausted phase | submit phase
  | contend phase | acquire phase | release phase | retain phase | service phase =>
    simp [StaticTasks.State.update, phase, successors]
  | peer other => exact (other rfl).elim

variable (a : Reading r n)

/-- The direct call is reached only after a successful delay. A possible
call in the underlying action table is not a promise of a call on the
fourth selection of the timed task. -/
def Reading.WorkerValid : Tool.WorkerCheck → Prop
  | .activation =>
    0 < n ∧ n ≤ 2 ∧
    ∀ world now, Step a.worker a.program world (initial a.program) (.worker a.worker.owner now)
      (.clock now) ⟨a.program.initial.update a.worker.owner .ready a.program.initial.store, .current now⟩
  | .call =>
    (∀ caller id, Tool.Reaches a.base caller id ↔
       (caller = .worker a.worker.owner ∧ id = 1) ∨
       (∃ i, i ≠ a.worker.owner ∧ caller = .worker i ∧ id = 2)) ∧
    ∀ world s pick deadline observed t,
      Step a.worker a.program world s pick (.submit deadline observed) t →
      deadline.ticks ≤ observed.ticks ∧ t.core.phase a.worker.owner = .waiting ∧
        t.core.store = s.core.store
  | .effects =>
    Tool.OperationSafe a.base 1 ∧
    ∀ world : World, world.Fits → ∀ s pick e t, Invariant a.worker a.program s →
      Step a.worker a.program world s pick e t → a.EffectsAt world s e t
  | .acquisition =>
    (∀ next, ¬Locking.Direct r.completed.info (.routine 1) next) ∧
    ∀ world s pick t, Step a.worker a.program world s pick .acquire t →
      s.core.Free ∧ s.core.phase a.worker.owner = .waiting ∧ t.core.phase a.worker.owner = .holding
  | .ceiling =>
    (97 : Nat) ≤ 97 ∧ (48 : Nat) ≤ 97 ∧
    (∀ world s pick t, Step a.worker a.program world s pick .acquire t →
      OriginalPrefix.workerPriority s.core a.worker.owner ≤ 97 ∧
      OriginalPrefix.workerPriority t.core a.worker.owner = 97) ∧
    ∀ s : StaticTasks.State n, s.phase a.worker.owner = .servicing →
      OriginalPrefix.workerPriority s a.worker.owner = 97
  | .nontermination =>
    closedLoop = true ∧
    (∀ world s now e t, Step a.worker a.program world s (.worker a.worker.owner now) e t →
      t.core.phase a.worker.owner ∈ successors (s.core.phase a.worker.owner)) ∧
    (∀ world s choices events t, Prefix a.worker a.program world s choices events t →
      s.core.phase a.worker.owner ≠ .dormant → t.core.phase a.worker.owner ≠ .dormant) ∧
    ∀ world : World, world.Fits → ∀ s, Invariant a.worker a.program s →
      ∀ pick, ∃ event t, Step a.worker a.program world s pick event t

theorem Reading.worker_valid (kind : Tool.WorkerCheck) : a.WorkerValid kind := by
  cases kind with
  | activation => exact ⟨a.base.safe.checked.nonempty, a.base.bounded, fun _ _ => .start rfl⟩
  | call =>
    refine ⟨fun _ _ => a.edges, ?_⟩
    intro world s pick deadline observed t step
    cases step with
    | submit _ _ due => exact ⟨due, by simp [StaticTasks.State.update], rfl⟩
  | effects => exact ⟨a.action, fun _ permitted _ _ _ _ => a.effects_at permitted⟩
  | acquisition =>
    refine ⟨a.action.2.2.1, ?_⟩
    intro world s pick t step
    cases step with
    | acquire pending free => exact ⟨free, pending, by simp [StaticTasks.State.update]⟩
  | ceiling =>
    refine ⟨Nat.le_refl _, Locking.linux_priority, ?_, (Tool.worker_safe a.base a.worker.owner .ceiling).2.2.2⟩
    intro world s pick t step
    cases step with
    | acquire pending => simp [OriginalPrefix.workerPriority, pending, StaticTasks.State.update]
  | nontermination =>
    exact ⟨rfl, fun _ _ _ _ _ => worker_step,
      fun _ _ _ _ _ trace => (trace.erase.persistent a.worker.owner).1,
      fun _ permitted _ => exists_step a.base.safe.checked a.ordinary permitted⟩

/-- Every untimed step remains possible on its own selection, including
when the producer is asleep, contending, servicing, or exhausted. -/
def Reading.PeerValid (i : Fin n) : Prop :=
  a.base.target i = 2 ∧ a.program.Entry i ∧
    ∀ world (s : State n) now visit t,
      StaticTasks.Step a.program world s.core (.worker i) visit t →
      Step a.worker a.program world s (.worker i now) (.peer i visit) ⟨t, s.reg⟩

def Reading.Valid (duty : Tool.Duty n) : Prop :=
  duty.Valid a.base ∧
  match duty with
  | .worker i _ kind =>
    (i = a.worker.owner → a.WorkerValid kind) ∧
    (i ≠ a.worker.owner → a.PeerValid i)
  | _ => True

theorem Reading.semantic {duty : Tool.Duty n} (required : Tool.Required a.base duty) :
    a.Valid duty := by
  refine ⟨Tool.semantic required, ?_⟩
  cases required with
  | worker i kind =>
    refine ⟨fun _ => a.worker_valid kind, ?_⟩
    intro other
    exact ⟨(a.peer other).1, (a.peer other).2, fun _ _ _ _ _ => Step.peer other⟩
  | _ => exact True.intro

/-- The delay expression reads the task's assigned Next. Its implicit
clock input and the volatile Clock read have no application write effect.
At every reachable delay, the external wait may return on a passed target
or after a timeout at the requested instant. -/
structure Reading.TimeFlow (a : Reading r n) : Prop where
  inputs : Global.clockTime ∈ a.inputs ∧ Global.clockTime ∉ a.writes
  outside : ∀ world s pick e t, Step a.worker a.program world s pick e t →
    e.clockInput = true → ¬(s.core.phase a.worker.owner).Owns ∧
      ¬(t.core.phase a.worker.owner).Owns ∧ t.core.store = s.core.store ∧
      e.visit a.worker = none
  initialized : ∀ world s pick e t, Step a.worker a.program world s pick e t →
    (∃ d, e = .wait d ∨ ∃ now, e = .submit d now) →
      ∃ prior deadline, s.reg = .delaying prior deadline
  delay : ∀ world : World, world.Fits → ∀ choices events t,
    Prefix a.worker a.program world (initial a.program) choices events t →
    ∀ prior deadline, t.reg = .delaying prior deadline →
    ∀ now, (∀ c ∈ choices, c.before now) →
      (effective now deadline ≤ now.ticks ↔ deadline.ticks ≤ now.ticks) ∧
      ∀ later : Time, now.ticks ≤ later.ticks → effective now deadline ≤ later.ticks →
        deadline.ticks ≤ later.ticks

theorem Reading.flow : a.TimeFlow := by
  refine ⟨⟨a.ownership.1, a.ownership.2.1⟩, fun _ _ _ _ _ => Step.outside, ?_, ?_⟩
  · rintro world s pick e t step ⟨_, rfl | ⟨_, rfl⟩⟩
    · cases step with | wait _ pending => exact ⟨_, _, pending⟩
    · cases step with | submit _ pending => exact ⟨_, _, pending⟩
  · intro world permitted choices events t trace prior deadline pending now monotone
    exact (trace.runtime a.base.safe.checked permitted pending now monotone).2

/-- Flow and timed loop closure complement the retained range checks. The
original-procedure checks, including initialization, are a separate prefix. -/
def Reading.clockWork (sites : List RangeSite) : List Semantics.Obligation :=
  [⟨.initialization, decide (PositiveMS a.period.ms ∧
       ((n = 1 ∧ r.completed.info.protectedRoutineCount = 1 ∧ a.base.barrier = none) ∨
        (n = 2 ∧ r.completed.info.protectedRoutineCount = 2 ∧ a.base.barrier.isSome)))⟩,
   ⟨.dataFlow, decide (a.base.target a.owner = 1 ∧
     (∀ i, i ≠ a.owner → a.base.target i = 2) ∧ a.period.span.ticks ≤ margin ∧
     Global.clockTime ∈ a.inputs ∧ Global.clockTime ∉ a.writes)⟩,
   ⟨.runTimeSafety, closedLoop⟩] ++
    sites.map fun site => ⟨.runTimeSafety, site.condition a.period⟩

theorem Reading.discharge {prior : List Semantics.Obligation}
    (done : Finished prior) (sites : List RangeSite) :
    Finished (prior ++ a.clockWork sites) := by
  apply finished
  apply (Semantics.discharge_iff _).mpr
  intro check member
  rcases List.mem_append.mp member with basic | clock
  · exact (Semantics.discharge_iff _).mp done.1 check basic
  rcases List.mem_append.mp clock with flow | ranges
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at flow
    rcases flow with rfl | rfl | rfl
    · apply decide_eq_true
      refine ⟨a.period.valid, ?_⟩
      rcases a.topology with one | ⟨two, count, b, present⟩
      · exact .inl one
      · exact .inr ⟨two, count, by simp [present]⟩
    · exact decide_eq_true ⟨a.producer, fun _ other => (a.peer other).1,
        a.period.bounds.2, a.flow.inputs⟩
    · rfl
  · obtain ⟨site, _, rfl⟩ := List.mem_map.mp ranges
    exact (arithmetic a.period site).1

theorem Reading.complete :
    Finished (Tool.inventory a.base a.base.checks (Tool.duties a.base) ++ a.clockWork rangeSites) ∧
    (∀ check ∈ a.base.checks, check.Valid) ∧
    (∀ d, Tool.Required a.base d → d ∈ Tool.duties a.base ∧ a.Valid d) ∧
    a.TimeFlow ∧ ∀ site, rangeSites.count site = 1 ∧ site.Valid a.period := by
  obtain ⟨done, scalar, _⟩ := Tool.complete a.base
  exact ⟨a.discharge done _, scalar, fun _ required => ⟨Tool.duties_exact.mpr required,
    a.semantic required⟩, a.flow, fun site => ⟨occurs_once site, (arithmetic _ site).2⟩⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
