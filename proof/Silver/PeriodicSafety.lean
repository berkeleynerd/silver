module

public import Silver.PeriodicHistory
public import Silver.StaticTaskToolSafety

@[expose] public section
noncomputable section

/-! Apply timed-prefix safety to the existing original-package action
table. The parser supplies the literal and topology. Nothing about the
initial clock value, scheduler or protected store is supplied by the author. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks.Periodic
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open ScalarProcedures (World)
open PackageBindings

variable {ctx : Context} {sources : ApplicationUnits.Bundle}
  {r : OriginalPrefix ctx sources} {n : Nat}

/-- Only the action reading is shared with the untimed route. Its
unconditional-loop schedules do not define the periodic execution. -/
structure Reading (r : OriginalPrefix ctx sources) (n : Nat) where
  base : Tool.Reading r n
  period : Period
  singleton : n = 1
  oneAction : r.completed.info.protectedRoutineCount = 1
  ordinary : base.barrier = none

abbrev Reading.program (a : Reading r n) := a.base.program

def Reading.worker (a : Reading r n) : Worker n where
  owner := ⟨0, a.base.safe.checked.nonempty⟩
  sole := by
    intro i
    have := a.singleton
    exact Fin.ext (by dsimp; omega)
  period := a.period

variable (a : Reading r n)

theorem Reading.target (i : Fin n) : a.base.target i = 1 := by
  have named := a.base.safe.resolved i
  exact Nat.le_antisymm (a.oneAction ▸ named.bound) named.positive

theorem Reading.edges {caller id} :
    Tool.Reaches a.base caller id ↔ caller = .worker a.worker.owner ∧ id = 1 := by
  constructor
  · intro path
    obtain ⟨i, rfl, rfl⟩ := Tool.edges.mp (Tool.path_is_direct path)
    exact ⟨congrArg Tool.Caller.worker (a.worker.sole i), a.target i⟩
  · rintro ⟨rfl, rfl⟩
    exact .direct (a.target _)

/-- The selected procedure's transfer proof covers every conforming
incoming frame. This includes the complete group of checks, the original
call-free code, the dispatched result and the effect summary. -/
theorem Reading.action : Tool.OperationSafe a.base 1 :=
  Tool.operation_safe a.base (by decide) (by simp [a.oneAction])

def Reading.effects : Effects :=
  (r.completed.info.routineAt (a.base.target a.worker.owner)).effects r.completed.info

/-- A time input is synchronized external Clock_Time. The only writable
global cells are those in the installed protected action. -/
inductive Global
  | clockTime
  | cell (id : Cell)
  deriving DecidableEq

def Reading.inputs : List Global := .clockTime :: a.effects.reads.map Global.cell
def Reading.writes : List Global := a.effects.writes.map Global.cell

theorem Reading.ownership :
    .clockTime ∈ a.inputs ∧ .clockTime ∉ a.writes ∧
    ∀ id, .cell id ∈ a.inputs ∨ .cell id ∈ a.writes →
      id ∈ r.spec.info.stateSchema.map StateDeclaration.cell := by
  obtain ⟨body, installed, _⟩ :=
    a.base.safe.table.procedure (a.base.safe.resolved a.worker.owner)
  have footprint := (a.base.safe.table.checked _ _ installed).covered
  rw [(a.base.safe.table.signature_effects installed).2] at footprint
  refine ⟨List.mem_cons_self, by simp [writes], ?_⟩
  intro id included
  simp [inputs, writes] at included
  exact footprint id included

variable {world : World} {s t : State n} {pick : Pick} {event : Event}
  {schedule : List Pick} {events : List Event}

/-- At each source step, clock reads and delay occur strictly outside
the protected action. All actual store updates run the resolved operation
on the acquired state, with empty outputs and no application events. -/
def Reading.EffectsAt (world : World) (s : State n) (e : Event) (t : State n) : Prop :=
  (e.clockInput = true →
    .clockTime ∈ a.inputs ∧ s.core.Free ∧ t.core.Free ∧ e.visit a.worker = none) ∧
  ChangesOnly a.effects.writes s.core.store t.core.store ∧
  match e with
  | .release _ result =>
    s.core.phase a.worker.owner = .holding ∧ t.core.phase a.worker.owner = .ready ∧
    t.core.store = result.store ∧ result.returned.outputs = [] ∧ result.returned.events = [] ∧
    ∃ entry, a.base.safe.table.library.procedureAt (a.base.target a.worker.owner) = some entry ∧
      entry.signature = ⟨[]⟩ ∧ entry.effects = a.effects ∧
      entry.run world s.core.store [] = some (t.core.store, result.returned)
  | _ => t.core.store = s.core.store

theorem Reading.effects_at (permitted : world.Fits) (before : Invariant a.worker a.program s)
    (step : Step a.worker a.program world s pick event t) : a.EffectsAt world s event t := by
  constructor
  · intro reads
    obtain ⟨free, unlocked, _, noAction⟩ := step.outside reads
    exact ⟨a.ownership.1, free, unlocked, noAction⟩
  cases step with
  | environment action => cases action <;> exact ⟨changesOnly_refl _ _, rfl⟩
  | release held _ action =>
    obtain ⟨_, store, outputs, quiet, entry, found, signature, effects, ran, written⟩ :=
      a.base.safe.release permitted before.core action
    rw [effects] at written
    exact ⟨written, held, by simp [StaticTasks.State.update], store, outputs, quiet,
      entry, found, signature, effects, ran⟩
  | _ => exact ⟨changesOnly_refl _ _, rfl⟩

theorem Reading.prefix_writes (permitted : world.Fits) (before : Invariant a.worker a.program s)
    (trace : Prefix a.worker a.program world s schedule events t) :
    ChangesOnly a.effects.writes s.core.store t.core.store := by
  induction trace with
  | empty => exact changesOnly_refl _ _
  | next step _ ih =>
    intro cell outside
    have first := (a.effects_at permitted before step).2.1 cell outside
    exact (ih (step.safe a.base.safe.checked permitted before) cell outside).trans first

/-- The task-local source state contains one Time_Span and one Time.
The prior in a delaying register is only a proof witness for the update. -/
def Register.locals (reg : Register) (period : Period) : List Int :=
  match reg with
  | .fresh => []
  | .current next | .delaying _ next => [period.span.ticks, next.ticks]

theorem storage (reg : Register) (period : Period) :
    (reg.locals period).length ≤ 2 ∧ ∀ x ∈ reg.locals period, Fits x := by
  cases reg with
  | fresh => simp [Register.locals]
  | current t | delaying _ t =>
    simp only [Register.locals, List.length_cons, List.length_nil, List.forall_mem_cons]
    exact ⟨by decide, period.span.fits, t.fits, by simp⟩

structure Result (a : Reading r n) (world : World) (events : List Event) (t : State n) : Prop where
  safe : Invariant a.worker a.program t
  schedule : a.period.schedule (events.filterMap Event.sample) (events.filterMap Event.submitted)
  timing : ∀ e ∈ events, e.Timing a.period
  balanced : events.filterMap Event.submitted =
    events.filterMap Event.completed ++ t.inFlight a.worker
  pending : (t.inFlight a.worker).length ≤ 1
  noQueue : t.core.queue = []
  history :
    let visits := events.filterMap (Event.visit a.worker)
    History r.spec.info.stateSchema world a.base.safe.table.operations a.program.initial.store
      (visits.map fun v => a.program.request v.worker) (visits.map Visit.result) t.core.store
  quiet : ∀ visit ∈ events.filterMap (Event.visit a.worker),
    visit.result.returned.outputs = [] ∧ visit.result.returned.events = []
  writes : ChangesOnly a.effects.writes a.program.initial.store t.core.store
  persistent : ∀ choice, ∃ event next, Step a.worker a.program world t choice event next

theorem Reading.result (permitted : world.Fits)
    (trace : Prefix a.worker a.program world (initial a.program) schedule events t) :
    Result a world events t := by
  have checked := a.base.safe.checked
  have first := initial_safe a.worker checked
  have safe := trace.safe checked permitted first
  obtain ⟨_, history, quiet, _⟩ := a.base.safe.prefixes world permitted _ _ _ trace.erase
  refine ⟨safe, trace.schedule checked permitted first, trace.timing, trace.balance, ?_, ?_,
    history, quiet, a.prefix_writes permitted first trace, exists_step checked a.ordinary permitted safe⟩
  · unfold State.inFlight
    split
    · cases t.reg.reached <;> simp
    · decide
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro i member
    exact (safe.core.procedures a.ordinary i).1 (StaticTasks.State.mem_queue.mp member)

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
