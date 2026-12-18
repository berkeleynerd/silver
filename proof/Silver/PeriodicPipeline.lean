module

public import Silver.PeriodicObligations
public import Silver.PeriodicMailbox
public import Silver.PeriodicRuntime
public import Silver.StaticTaskToolPipeline

@[expose] public section
noncomputable section

/-! The periodic route uses the same proof job and protected inventory.
The arithmetic checks accompany that precise generation and proof. A
separate machine supplies the compiled partition's timed transitions. The
untimed initial state and transition interface are not used on this route. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected (Finished)
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver (Host Job)
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {n : Nat}
  {r : OriginalPrefix ctx sources} {host : Host} {Artifact : Type}

/-- The producer's five time-range checks are identified by operation
occurrence in this job. Physical coordinates are checked by the separate
report policy. No arithmetic site can be eliminated or counted twice. -/
structure Machine (n : Nat) (Artifact : Type) where
  ranges : Job → Tool.Generated n → List RangeSite
  initial : Artifact → State n → Prop
  transition : Artifact → World → State n → Pick n → Event n → State n → Prop

def work (a : Reading r n) (output : Tool.Generated n) (sites : List RangeSite) :=
  output.obligations a.base ++ a.clockWork sites

structure Verified (a : Reading r n) (output : Tool.Generated n) (sites : List RangeSite) : Prop where
  underlying : Tool.Checked a.base output
  ranges : sites.Perm rangeSites
  scalar : ∀ check ∈ output.checks, check.Valid
  effects : a.TimeFlow
  required : ∀ d, d ∈ output.extra ↔ Tool.Required a.base d
  valid : ∀ d ∈ output.extra, a.Valid d
  arithmetic : ∀ site, sites.count site = 1 ∧ site.Valid a.period
  finished : Finished (work a output sites)

variable {a : Reading r n} {output : Tool.Generated n}
  {tools : Tool.Tools n Artifact} {machine : Machine n Artifact}

theorem verified {sites : List RangeSite} (coverage : Tool.Coverage tools host a.base output)
    (ranges : sites.Perm rangeSites) : Verified a output sites := by
  have base := Tool.checked coverage
  refine ⟨base, ranges, fun _ member => Predicate.Check.fragment_valid (base.scalar _ member),
    a.flow, fun _ => coverage.exact, fun _ member => a.semantic (coverage.exact.mp member), ?_,
    a.discharge base.finished sites⟩
  intro site
  exact ⟨(ranges.count_eq site).trans (occurs_once site), (arithmetic a.period site).2⟩

/-- The bounded solver premise is invoked on the complete verified
workload for this generation. Compilation must preserve the initial state
and one runtime step at a safe input. Neither the release recurrence nor
the safety of a complete execution is supplied by the tool contract. -/
structure Contract (host : Host) (tools : Tool.Tools n Artifact) (machine : Machine n Artifact)
    (a : Reading r n) : Prop where
  parseCompletes : ∃ p, tools.parse (a.base.job host) p
  generationCompletes : ∀ p, tools.parse (a.base.job host) p →
    ∃ output g, tools.generate (a.base.job host) output g
  generationFaithful : ∀ output g, tools.generate (a.base.job host) output g →
    Tool.Coverage tools host a.base output ∧ (machine.ranges (a.base.job host) output).Perm rangeSites
  boundedProofCompletes : ∀ output g, tools.generate (a.base.job host) output g →
    Verified a output (machine.ranges (a.base.job host) output) →
      ∃ v, tools.prove (a.base.job host) output v
  fixedLibraryProofCompletes : ∀ p, tools.parse (a.base.job host) p →
    ∃ l, tools.verifyFixedLibrary (a.base.job host) l
  buildCompletes : ∀ p, tools.parse (a.base.job host) p →
    ∃ artifact b, tools.build (a.base.job host) artifact b
  compilationInitial : ∀ artifact b, tools.build (a.base.job host) artifact b →
    ∀ s, machine.initial artifact s ↔ s = initial a.program
  compilationStep : ∀ artifact b, tools.build (a.base.job host) artifact b →
    ∀ world : World, world.Fits → ∀ s, Invariant a.worker a.program s → ∀ pick event t,
      machine.transition artifact world s pick event t ↔
        RuntimeStep a.worker a.program world s pick event t

inductive Trace (machine : Machine n Artifact) (artifact : Artifact) (world : World) :
    State n → List (Pick n) → List (Event n) → State n → Prop
  | empty (s) : Trace machine artifact world s [] [] s
  | next {s pick event t rest events final}
      (step : machine.transition artifact world s pick event t)
      (tail : Trace machine artifact world t rest events final) :
      Trace machine artifact world s (pick :: rest) (event :: events) final

def Machine.executed (machine : Machine n Artifact) (artifact : Artifact) (world : World)
    (choices : List (Pick n)) (events : List (Event n)) (final : State n) : Prop :=
  ∃ first, machine.initial artifact first ∧ Trace machine artifact world first choices events final

variable {artifact : Artifact} {b : Nat} {world : World}
  {s t : State n} {choices : List (Pick n)} {events : List (Event n)}

theorem Trace.source (trace : Trace machine artifact world s choices events t)
    (contract : Contract host tools machine a)
    (built : tools.build (a.base.job host) artifact b)
    (permitted : world.Fits) (before : Invariant a.worker a.program s) :
    Prefix a.worker a.program world s choices events t := by
  induction trace with
  | empty => exact .empty _
  | next step _ ih =>
    have actual := (contract.compilationStep _ _ built world permitted _ before _ _ _).mp step
    have source := actual.source before
    exact .next source (ih (source.safe a.base.safe.checked permitted before))

theorem compiled (trace : Prefix a.worker a.program world s choices events t)
    (contract : Contract host tools machine a)
    (built : tools.build (a.base.job host) artifact b)
    (permitted : world.Fits) (before : Invariant a.worker a.program s)
    (ordered : Ordered choices) (after : ∀ c ∈ choices, c.after s.reg) :
    Trace machine artifact world s choices events t := by
  induction trace with
  | empty => exact .empty _
  | next step _ ih =>
    have observed := step.runtime before (after _ List.mem_cons_self)
    have actual := (contract.compilationStep _ _ built world permitted _ before _ _ _).mpr observed
    obtain ⟨later, lower⟩ := step.ordered_tail ordered after
    exact .next actual (ih (step.safe a.base.safe.checked permitted before) later lower)

/-- Compiled prefixes are safe without a progress or deadline premise.
The reverse realization direction uses nondecreasing observations, the
assumption needed to rule out impossible backward-clock schedules. -/
structure Partition (machine : Machine n Artifact) (a : Reading r n) (artifact : Artifact) : Prop where
  initialized : ∀ strings input flag, ∃ e : r.Elaboration strings input flag, ∃ first,
    machine.initial artifact first ∧ first.core.phase = (fun _ => .dormant) ∧
    first.core.mainReturned = false ∧ first.reg = .fresh ∧
    first.core.store = Specification.loadOrderedComponents strings input flag 1 e.values
      ⟨Integer.emptyStore, Boolean.emptyStore⟩ e.readings
  exact : ∀ world : World, world.Fits → ∀ choices events final, Ordered choices →
    (machine.executed artifact world choices events final ↔
      Prefix a.worker a.program world (initial a.program) choices events final)
  sourceTail : ∀ world : World, world.Fits → ∀ s, Invariant a.worker a.program s →
    ∀ choices events final, Trace machine artifact world s choices events final →
      Prefix a.worker a.program world s choices events final
  compiledTail : ∀ world : World, world.Fits → ∀ s, Invariant a.worker a.program s →
    ∀ choices events final, Ordered choices → (∀ c ∈ choices, c.after s.reg) →
      Prefix a.worker a.program world s choices events final →
        Trace machine artifact world s choices events final
  schedules : ∀ world : World, world.Fits → ∀ choices, Ordered choices →
    ∃ events final, machine.executed artifact world choices events final
  safe : ∀ world : World, world.Fits → ∀ choices events final,
    machine.executed artifact world choices events final →
    Prefix a.worker a.program world (initial a.program) choices events final ∧
      Result a world events final

theorem partition (contract : Contract host tools machine a)
    (built : tools.build (a.base.job host) artifact b) :
    Partition machine a artifact := by
  have init := contract.compilationInitial _ _ built
  have first := (init (initial a.program)).mpr rfl
  have start := initial_safe a.worker a.base.safe.checked
  have source {world : World} (permitted : world.Fits) {choices events final}
      (ran : machine.executed artifact world choices events final) :
      Prefix a.worker a.program world (initial a.program) choices events final := by
    obtain ⟨state, started, trace⟩ := ran
    cases (init state).mp started
    exact trace.source contract built permitted start
  have realize {world : World} (permitted : world.Fits) {choices events final}
      (ordered : Ordered choices)
      (ran : Prefix a.worker a.program world (initial a.program) choices events final) :
      machine.executed artifact world choices events final :=
    ⟨_, first, compiled ran contract built permitted start ordered (fun c _ => initial_after _ c)⟩
  refine ⟨?_, fun _ permitted _ _ _ ordered =>
    ⟨source permitted, realize permitted ordered⟩,
    fun _ permitted _ safe _ _ _ trace => trace.source contract built permitted safe,
    fun _ permitted _ safe _ _ _ order later trace => compiled trace contract built permitted safe order later,
    ?_, ?_⟩
  · intro strings input flag
    obtain ⟨e, loaded, _⟩ := a.base.safe.initialized strings input flag
    exact ⟨e, _, first, rfl, rfl, rfl, loaded.symm⟩
  · intro world permitted choices ordered
    obtain ⟨_, _, trace⟩ := run a.base.safe.checked a.ordinary permitted start choices
    exact ⟨_, _, realize permitted ordered trace⟩
  · intro world permitted choices events final ran
    have trace := source permitted ran
    exact ⟨trace, a.result permitted trace⟩

/-- A runnable consumer can advance on the compiled partition while the
producer delays or after it has exhausted every possible release. -/
theorem Partition.peer_progress (partition : Partition machine a artifact)
    (permitted : world.Fits) (ran : machine.executed artifact world choices events s)
    {i : Fin n} (other : i ≠ a.worker.owner) (unqueued : s.core.phase i ≠ .queued)
    (outside : ¬(s.core.phase a.worker.owner).Owns) {now : Time} (after : s.reg.before now) :
    ∃ visit u, machine.transition artifact world s (.worker i now) (.peer i visit) ⟨u, s.reg⟩ ∧
      u ≠ s.core ∧ u.phase a.worker.owner = s.core.phase a.worker.owner := by
  have safe := (partition.safe world permitted _ _ _ ran).2.safe
  obtain ⟨visit, u, step, change, owner⟩ := a.peer_progress permitted safe other unqueued outside now
  have order : Ordered [Pick.worker i now] := by simp [Ordered]
  have later : ∀ c ∈ [Pick.worker i now], c.after s.reg := by simp [Pick.after, after]
  have trace := partition.compiledTail world permitted _ safe _ _ _ order later
    (.next step (.empty _))
  cases trace with
  | next actual tail =>
    cases tail
    exact ⟨visit, u, actual, change, owner⟩

/-- A consumer can queue during activation before a first Clock result
already at the horizon. Every ordered continuation is realizable. Even
arbitrary compiled continuations preserve the queued call and the store. -/
theorem Partition.indefinite_queue (partition : Partition machine a artifact)
    (permitted : world.Fits) {i : Fin n} (other : i ≠ a.worker.owner)
    (closed : ¬a.program.Open i a.program.initial.store) :
    ∃ s, machine.executed artifact world (queuedPicks a.worker i cutoff)
      (queuedEvents i cutoff) s ∧ s.core.phase i = .queued ∧ s.reg = .current cutoff ∧
    ∀ choices, (Ordered choices → (∀ c ∈ choices, c.after s.reg) →
      ∃ events t, Trace machine artifact world s choices events t) ∧
    ∀ events t, Trace machine artifact world s choices events t →
      t.core.phase i = .queued ∧ t.core.store = s.core.store ∧
        events.filterMap (Event.visit a.worker) = [] := by
  obtain ⟨s, trace, waiting, ready, _, head, _⟩ := a.initial_queue (world := world) other closed cutoff
  have order : Ordered (queuedPicks a.worker i cutoff) := by
    simp [Ordered, queuedPicks, Pick.before]
  have safe := trace.safe a.base.safe.checked permitted (initial_safe a.worker a.base.safe.checked)
  refine ⟨s, (partition.exact world permitted _ _ _ order).mpr trace, waiting, head, ?_⟩
  intro choices
  constructor
  · intro ordered later
    obtain ⟨_, _, source⟩ := run a.base.safe.checked a.ordinary permitted safe choices
    exact ⟨_, _, partition.compiledTail world permitted _ safe _ _ _ ordered later source⟩
  · intro events t tail
    have source := partition.sourceTail world permitted _ safe _ _ _ tail
    exact a.permanent_queue source ready head a.period.boundary.2.1 other waiting

/-- The service schedule uses the original deadline even if the
observed expiration is late. It lies in the reverse simulation domain. -/
theorem signal_ordered (w : Worker n) (i : Fin n) {origin deadline observed : Time}
    (armed : advance origin w.period.span = some (.arm deadline)) (due : deadline.ticks ≤ observed.ticks) :
    Ordered (queuedPicks w i origin ++ [.worker w.owner origin, .worker w.owner observed,
      .worker w.owner observed, .worker w.owner observed, .worker w.owner observed]) := by
  have value := ((w.period.arm_iff ..).mp armed).1
  have positive := w.period.bounds.1
  have order : origin.ticks ≤ observed.ticks := by omega
  simp [Ordered, queuedPicks, Pick.before, order]

/-- A compiled witness for every initial closed barrier that the first
producer action opens. Its entry visit consumes that exact poststore. -/
theorem Partition.signal (partition : Partition machine a artifact)
    (permitted : world.Fits) {i : Fin n} (other : i ≠ a.worker.owner)
    (closed : ¬a.program.Open i a.program.initial.store)
    {origin deadline observed : Time} (armed : advance origin a.period.span = some (.arm deadline))
    (due : deadline.ticks ≤ observed.ticks) {sent : Observation}
    (signal : ActionAt a.program.schema world a.program.operations a.program.initial.store
      (a.program.request a.worker.owner) sent) (opened : a.program.Open i sent.store) :
    ∃ received t, machine.executed artifact world
      (queuedPicks a.worker i origin ++ [.worker a.worker.owner origin,
        .worker a.worker.owner observed, .worker a.worker.owner observed,
        .worker a.worker.owner observed, .worker a.worker.owner observed])
      (queuedEvents i origin ++ [.arm origin deadline, .submit deadline observed, .acquire,
        .retain deadline sent, .service deadline i received]) t ∧
      ActionAt a.program.schema world a.program.operations sent.store (a.program.request i) received ∧
      t.core.store = received.store ∧ t.core.phase a.worker.owner = .ready ∧
      t.core.phase i = .ready ∧ t.core.Free ∧ t.core.queue = [] := by
  obtain ⟨result, t, trace, done⟩ := a.signal permitted other closed armed due signal opened
  have order := signal_ordered a.worker i armed due
  exact ⟨result, t, (partition.exact world permitted _ _ _ order).mpr trace, done⟩

structure Execution (host : Host) (tools : Tool.Tools n Artifact) (machine : Machine n Artifact)
    (a : Reading r n) (artifact : Artifact) (steps : Nat) : Prop where
  source : Finished (Tool.inventory a.base a.base.checks (Tool.duties a.base) ++ a.clockWork rangeSites)
  generated : ∃ output, Tool.Run tools host a.base output artifact steps ∧
    Tool.Coverage tools host a.base output ∧ Verified a output (machine.ranges (a.base.job host) output)
  partition : Partition machine a artifact

theorem automatic (contract : Contract host tools machine a) :
    ∃ artifact steps, Execution host tools machine a artifact steps := by
  obtain ⟨p, parsed⟩ := contract.parseCompletes
  obtain ⟨output, g, generated⟩ := contract.generationCompletes p parsed
  obtain ⟨cover, ranges⟩ := contract.generationFaithful output g generated
  have checked : Verified a _ _ := verified cover ranges
  obtain ⟨v, proved⟩ := contract.boundedProofCompletes output g generated checked
  obtain ⟨l, library⟩ := contract.fixedLibraryProofCompletes p parsed
  obtain ⟨artifact, b, built⟩ := contract.buildCompletes p parsed
  have ran : Tool.Run tools host a.base output artifact (p + g + v + l + b) :=
    ⟨checked.underlying, p, g, v, l, b, parsed, generated, proved, library, built, rfl⟩
  exact ⟨artifact, _, a.complete.1, ⟨output, ran, cover, checked⟩, partition contract built⟩

/-- A consistency witness using the finite discharge relation. The
unrelated untimed machine fields have no transitions on this route. -/
def modelTools (host : Host) (a : Reading r n) : Tool.Tools n Job :=
  {Tool.modelTools host a.base with
    prove := fun unit output v => unit = a.base.job host ∧
      Semantics.DischargeSteps (work a output rangeSites) true v
    initial := fun _ _ => False
    transition := fun _ _ _ _ _ _ => False}

def modelMachine (host : Host) (a : Reading r n) : Machine n Job where
  ranges := fun _ _ => rangeSites
  initial := fun artifact s => artifact = a.base.job host ∧ s = initial a.program
  transition := fun artifact world s pick event t =>
    artifact = a.base.job host ∧ RuntimeStep a.worker a.program world s pick event t

theorem model_contract (host : Host) (a : Reading r n) :
    Contract host (modelTools host a) (modelMachine host a) a where
  parseCompletes := ⟨1, rfl, rfl⟩
  generationCompletes := fun _ _ => ⟨_, 1, rfl, rfl, rfl⟩
  generationFaithful := by
    intro output g generated
    have cover := (Tool.model_contract host a.base).generationFaithful output g generated
    exact ⟨⟨cover.source, cover.complete, cover.structural⟩, List.Perm.refl _⟩
  boundedProofCompletes := by
    intro output g _ bounded
    obtain ⟨steps, _, ran⟩ := bounded.finished.2
    exact ⟨steps, rfl, ran⟩
  fixedLibraryProofCompletes := fun _ _ => ⟨_, rfl⟩
  buildCompletes := fun _ _ => ⟨_, 1, rfl, rfl, rfl⟩
  compilationInitial := fun _ _ built _ => ⟨And.right, fun same => ⟨built.2.1, same⟩⟩
  compilationStep := fun _ _ built _ _ _ _ _ _ _ => ⟨And.right, fun step => ⟨built.2.1, step⟩⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
