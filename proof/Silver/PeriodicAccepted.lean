module

public import Silver.PeriodicPipeline
public import Silver.StaticTaskAccepted
public import Silver.PeriodicSource

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver (Host)
open PackageBindings

namespace Periodic

def RangeSite.position (site : RangeSite) (t : Reader.Timing) : Nat :=
  match site with
  | .milliseconds => t.milliseconds
  | .marginMinus => t.marginMinus
  | .seconds => t.seconds
  | .periodMinus => t.periodMinus
  | .addition => t.addition

def RangeSite.symbol : RangeSite → Char
  | .milliseconds | .seconds => '.'
  | .marginMinus | .periodMinus => '-'
  | .addition => '+'

def Located (text : Source) (t : Reader.Timing) (site : RangeSite) : Prop :=
  1 ≤ site.position t ∧ site.position t ≤ text.length ∧
    text[site.position t - 1]? = some site.symbol.toNat

def OrderedSites (t : Reader.Timing) : Prop :=
  t.milliseconds < t.marginMinus ∧ t.marginMinus < t.seconds ∧
    t.seconds < t.periodMinus ∧ t.periodMinus < t.addition

theorem OrderedSites.distinct {t} (ordered : OrderedSites t) (x y : RangeSite)
    (same : x.position t = y.position t) : x = y := by
  obtain ⟨a, b, c, d⟩ := ordered
  cases x <;> cases y <;> first | rfl | (simp only [RangeSite.position] at same; omega)

/-- The constructor dots and the two different subtractions remain
distinguishable even with several operations on the same line. -/
theorem positions {text p c} (sites : WorkerSpans.Sites text p c) :
    (∀ site, Located text c.timing site) ∧ OrderedSites c.timing := by
  have atByte {pos ch after} (site : WorkerSpans.AtSite text pos ch after) :
      1 ≤ pos ∧ pos ≤ text.length ∧ text[pos - 1]? = some ch.toNat := by
    have inside := (List.getElem?_eq_some_iff.mp site.found).1
    exact ⟨site.first, by omega, site.found⟩
  constructor
  · intro site
    cases site with
    | milliseconds => exact atByte sites.ms
    | marginMinus => exact atByte sites.minus
    | seconds => exact atByte sites.seconds
    | periodMinus => exact atByte sites.subtract
    | addition => exact atByte sites.plus
  · exact ⟨Nat.lt_of_lt_of_le sites.ms.advances (Nat.le_trans sites.threshold.1 sites.threshold.2),
      sites.minus.advances,
      Nat.lt_of_lt_of_le sites.seconds.advances (Nat.le_trans sites.guard.1 sites.guard.2),
      sites.subtract.advances⟩

/-- Evaluate both parsed numerals and the exact left-associative guard.
The checked addition occurs only when the comparison succeeds. -/
def capturedUpdate (c : Reader.Capture) (next : Time) : Option Update := do
  let period ← milliseconds c.period.value
  let safety ← seconds c.reserve.value
  let top ← timeLast.minus safety
  let threshold ← top.minus period
  if next.ticks ≤ threshold.ticks then return .arm (← next.plus period)
  else return .exhausted

theorem captured_update (c : Reader.Capture) (p : Period)
    (duration : c.period.value = p.ms) (guard : c.reserve.value = 15811200) (next : Time) :
    capturedUpdate c next = advance next p.span := by
  simp only [capturedUpdate, duration, guard, p.converted, Option.bind_eq_bind,
    Option.bind_some, advance]
  rfl

/-- A pending absolute delay on an observed Linux schedule has a positive
target. For each possible internal sample the service either uses the
exact future deadline or observes an already expired request. This gives
no scheduling guarantee and does not require a bound on preemption. -/
theorem Partition.linux_wait {ctx : Context} {sources : ApplicationUnits.Bundle}
    {r : OriginalPrefix ctx sources} {n : Nat} {Artifact : Type}
    {machine : Machine n Artifact} {a : Reading r n} {artifact : Artifact}
    {world : ScalarProcedures.World} {choices events final prior deadline}
    (partition : Partition machine a artifact) (permitted : world.Fits)
    (ordered : Ordered choices) (samples : ∀ now, .worker a.worker.owner now ∈ choices → 0 ≤ now.ticks)
    (ran : machine.executed artifact world choices events final)
    (pending : final.reg = .delaying prior deadline) :
    0 ≤ prior.ticks ∧ 0 < deadline.ticks ∧ deadline.ticks ≤ horizon ∧
      ∀ sample : Time, prior.ticks ≤ sample.ticks → 0 ≤ sample.ticks ∧
        (sample.ticks < deadline.ticks →
          Fits (sample.ticks + margin) ∧ effective sample deadline = deadline.ticks) ∧
        (effective sample deadline ≤ sample.ticks ↔ deadline.ticks ≤ sample.ticks) := by
  have source := (partition.exact world permitted _ _ _ ordered).mp ran
  have checked := a.base.safe.checked
  have start := initial_safe a.worker checked
  have lower := source.nonnegative checked permitted start samples
    (by simp [initial, Register.reached])
  have valid := (source.safe checked permitted start).control
  rw [pending] at lower valid
  have previous := lower prior rfl
  have positive := a.worker.period.bounds.1
  obtain ⟨value, limit⟩ := (a.worker.period.arm_iff ..).mp valid.2
  refine ⟨previous, by omega, limit, ?_⟩
  intro sample monotone
  have actual := a.worker.period.runtime valid.2 sample monotone
  exact ⟨Int.le_trans previous monotone, actual.1, actual.2.1⟩

end Periodic
namespace Inventory

attribute [local irreducible] Reader.capture Native.scan Reader.decimal

variable {ctx : Context} {sources : ApplicationUnits.Bundle} (a : Inventory ctx sources)

/-- Zero selects the ordinary execution exactly when the task reader
found no clock context. All workers then have empty timing data. -/
theorem untimed_source (ordinary : a.periodMS = 0) :
    Reader.selected sources = false ∧ ∀ w ∈ a.original.workers, w.timing = {} := by
  have direct : Reader.selected sources = false := by
    cases h : Reader.selected sources with
    | true => exact (a.periodic_iff.mpr h ordinary).elim
    | false => rfl
  exact ⟨direct, a.ordinary_timing direct⟩

def timed (active : a.periodMS ≠ 0) : Periodic.Reading a.original a.original.workers.length where
  base := a.reading
  period := ⟨a.periodMS, (a.periodic active).1⟩
  owner := a.owner active
  producer := a.owner_target active
  topology := (a.periodic active).2

/-- The periodic semantics takes its action, local values and five
arithmetic checks from the selected procedure caller on the original bytes.
The entry caller, when present, has an empty timing record. -/
structure TimedSource (active : a.periodMS ≠ 0) (w : Reader.Worker) (after : Nat) : Prop
    extends a.PeriodicSource w after where
  worker : a.worker (a.timed active).worker.owner = w
  peer : ∀ i, i ≠ (a.timed active).worker.owner →
    (a.worker i).target = 2 ∧ (a.worker i).timing = {}
  action : a.reading.target (a.timed active).worker.owner = w.target
  located : ∀ site, Periodic.Located (sources.prefix .packageBody) w.timing site
  ordered : Periodic.OrderedSites w.timing
  evaluated :
    let text := sources.prefix .packageBody
    let c := Reader.capture Native.plan text (Reader.word text w.completion.after "is")
    let period := (a.timed active).worker.period
    c.period.value = period.ms ∧
      Periodic.milliseconds c.period.value = some period.span ∧
      Periodic.seconds c.reserve.value = some Periodic.reserve ∧
      ∀ next, Periodic.capturedUpdate c next = Periodic.advance next period.span
  checks : ∀ site, Periodic.rangeSites.count site = 1 ∧
    site.condition (a.timed active).period = true ∧ site.Valid (a.timed active).period

/-- Both the physical time sites and the logical procedure calls
identify exactly the same declaration index. -/
theorem TimedSource.producer {a : Inventory ctx sources} {active w after}
    (source : a.TimedSource active w after) (i : Fin a.original.workers.length) :
    ((a.worker i).timing.periodMS ≠ 0 ↔ i = (a.timed active).worker.owner) ∧
      ((a.worker i).target = 1 ↔ i = (a.timed active).worker.owner) := by
  by_cases same : i = (a.timed active).worker.owner
  · subst i
    exact ⟨iff_of_true (by rw [source.worker, source.duration]; exact active) rfl,
      iff_of_true (source.action.trans source.target) rfl⟩
  · obtain ⟨target, timing⟩ := source.peer i same
    have zero : (a.worker i).timing.periodMS = 0 := congrArg Reader.Timing.periodMS timing
    exact ⟨iff_of_false (fun positive => positive zero) same,
      iff_of_false (by rw [target]; decide) same⟩

/-- Ordinals are zero-based here. In particular a consumer-first
mailbox attaches Clock, delay and the five arithmetic sites to slot one. -/
theorem TimedSource.declaration_order {a : Inventory ctx sources} {active w after}
    (source : a.TimedSource active w after) :
    (a.original.workers = [w] ∧ (a.timed active).worker.owner.val = 0 ∧ a.barrier = none) ∨
    ∃ c b, ((a.original.workers = [w,c] ∧ (a.timed active).worker.owner.val = 0) ∨
      (a.original.workers = [c,w] ∧ (a.timed active).worker.owner.val = 1)) ∧
      c.target = 2 ∧ c.timing = {} ∧ a.barrier = some b := by
  have index : (a.timed active).worker.owner.val = Reader.timedIndex a.original.workers :=
    a.owner_val active
  have positive : w.timing.periodMS ≠ 0 := by rw [source.duration]; exact active
  rcases source.toPeriodicSource.rows with ⟨one, empty⟩ | ⟨c, b, pair, target, timing, present⟩
  · exact .inl ⟨one, index.trans (congrArg Reader.timedIndex one), empty⟩
  refine .inr ⟨c, b, ?_, target, timing, present⟩
  rcases pair with first | second
  · exact .inl ⟨first, by rw [index, first]; simp [Reader.timedIndex, positive]⟩
  · refine .inr ⟨second, ?_⟩
    have zero : c.timing.periodMS = 0 := congrArg Reader.Timing.periodMS timing
    rw [index, second]
    simp [Reader.timedIndex, zero, positive]

theorem TimedSource.distinct {a : Inventory ctx sources} {active w after}
    (source : a.TimedSource active w after) (x y : Periodic.RangeSite)
    (same : x.position w.timing = y.position w.timing) : x = y :=
  source.ordered.distinct x y same

theorem timed_source (active : a.periodMS ≠ 0) : ∃ w after, a.TimedSource active w after := by
  obtain ⟨w, after, source⟩ := a.periodic_source active
  obtain ⟨sites, guard, timing, _⟩ := source.captured
  refine ⟨w, after, source, source.owner active, a.peer_target active,
    congrArg Reader.Worker.target (source.owner active),
    ?_, ?_, ?_, fun site => ⟨Periodic.occurs_once site, Periodic.arithmetic _ site⟩⟩
  · rw [timing]
    exact (Periodic.positions sites).1
  · rw [timing]
    exact (Periodic.positions sites).2
  · have duration := sites.value.symm.trans
      ((congrArg Reader.Timing.periodMS timing).symm.trans source.duration)
    refine ⟨duration, ?_, ?_, Periodic.captured_update _ _ duration guard⟩
    · rw [duration]
      exact (a.timed active).period.converted
    · rw [guard]
      exact Periodic.guard_constants.1

theorem timed_automatic (active : a.periodMS ≠ 0) {host : Host} {Artifact : Type}
    {tools : Tool.Tools a.original.workers.length Artifact}
    {machine : Periodic.Machine a.original.workers.length Artifact}
    (contract : Periodic.Contract host tools machine (a.timed active)) :
    ∃ artifact steps, Periodic.Execution host tools machine (a.timed active) artifact steps :=
  Periodic.automatic contract

end Inventory
end Silver.Packages.ProtectedObjects.StaticTasks
