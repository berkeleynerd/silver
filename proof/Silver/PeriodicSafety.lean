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
  owner : Fin n
  producer : base.target owner = 1
  topology : (n = 1 ∧ r.completed.info.protectedRoutineCount = 1 ∧ base.barrier = none) ∨
    (n = 2 ∧ r.completed.info.protectedRoutineCount = 2 ∧ ∃ b, base.barrier = some b)

abbrev Reading.program (a : Reading r n) := a.base.program

def Reading.worker (a : Reading r n) : Worker n := ⟨a.owner, a.period⟩

variable (a : Reading r n)

theorem Reading.ordinary : ¬a.program.Entry a.worker.owner := by
  rintro ⟨b, present, target⟩
  have second := (a.base.safe.guard b present).1
  have first : a.base.target a.owner = b.target := target
  simp [a.producer, second] at first

theorem Reading.peer {i : Fin n} (other : i ≠ a.worker.owner) :
    a.base.target i = 2 ∧ a.program.Entry i := by
  rcases a.topology with ⟨one, _⟩ | ⟨two, _, b, present⟩
  · exact (other (Fin.ext (by omega))).elim
  obtain ⟨ordinal, _, _, _, _, _, _, ⟨j, called⟩⟩ := a.base.safe.guard b present
  have distinct : j ≠ a.worker.owner := by
    intro same
    have target : a.base.target a.owner = 2 := (congrArg a.base.target same.symm).trans called
    simp [a.producer] at target
  have same : j = i := Fin.ext (by omega)
  subst j
  exact ⟨called, b, present, called.trans ordinal.symm⟩

/-- Service is a visit on behalf of the entry caller. It creates no
additional call edge from the producer to the entry. -/
theorem Reading.edges {caller id} :
    Tool.Reaches a.base caller id ↔
      (caller = .worker a.worker.owner ∧ id = 1) ∨
      (∃ i, i ≠ a.worker.owner ∧ caller = .worker i ∧ id = 2) := by
  constructor
  · intro path
    obtain ⟨i, rfl, rfl⟩ := Tool.edges.mp (Tool.path_is_direct path)
    by_cases same : i = a.worker.owner
    · subst i
      exact .inl ⟨rfl, a.producer⟩
    · exact .inr ⟨i, same, rfl, (a.peer same).1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨i, other, rfl, rfl⟩)
    · exact .direct a.producer
    · exact .direct (a.peer other).1

theorem Reading.action : Tool.OperationSafe a.base 1 := by
  have bound := (a.base.safe.resolved a.owner).bound
  rw [a.producer] at bound
  exact Tool.operation_safe a.base (by decide) bound

def Reading.actionEffects (i : Fin n) : Effects :=
  (r.completed.info.routineAt (a.base.target i)).effects r.completed.info

/-- Include the separately evaluated entry barrier and both bodies in
the package footprint. Each individual visit keeps its tighter mask. -/
def Reading.effects : Effects where
  reads := (a.base.barrier.toList.map fun b => .boolean b.cell) ++
    (List.finRange n).flatMap (fun i => (a.actionEffects i).reads)
  writes := (List.finRange n).flatMap (fun i => (a.actionEffects i).writes)

/-- A time input is synchronized external Clock_Time. The only writable
global cells are those in the installed protected actions. -/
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
  have footprint (i : Fin n) (id : Cell) (included : (a.actionEffects i).Captures id) :
      id ∈ r.spec.info.stateSchema.map StateDeclaration.cell := by
    obtain ⟨body, installed, _⟩ := a.base.safe.table.procedure (a.base.safe.resolved i)
    have covered := (a.base.safe.table.checked _ _ installed).covered
    rw [(a.base.safe.table.signature_effects installed).2] at covered
    exact covered id included
  refine ⟨List.mem_cons_self, by simp [writes], ?_⟩
  intro id included
  simp only [inputs, writes, List.mem_cons, List.mem_map, Global.cell.injEq,
    reduceCtorEq, false_or, exists_eq_right] at included
  rcases included with read | write
  · rcases List.mem_append.mp read with guard | action
    · obtain ⟨b, present, rfl⟩ := List.mem_map.mp guard
      obtain ⟨initial, member⟩ := a.base.safe.checked.cell b (Option.mem_toList.mp present)
      exact List.mem_map.mpr ⟨_, member, rfl⟩
    · obtain ⟨i, _, member⟩ := List.mem_flatMap.mp action
      exact footprint i id (.inl member)
  · obtain ⟨i, _, member⟩ := List.mem_flatMap.mp write
    exact footprint i id (.inr member)

variable {world : World} {s t : State n} {pick : Pick n} {event : Event n}
  {schedule : List (Pick n)} {events : List (Event n)}

/-- At each source step, time inputs occur outside producer ownership.
All actual store updates run the logical caller's operation on its
acquired state, with empty outputs and no application events. -/
def Reading.EffectsAt (world : World) (s : State n) (e : Event n) (t : State n) : Prop :=
  (e.clockInput = true →
    .clockTime ∈ a.inputs ∧ ¬(s.core.phase a.worker.owner).Owns ∧
      ¬(t.core.phase a.worker.owner).Owns ∧ e.visit a.worker = none) ∧
  ChangesOnly a.effects.writes s.core.store t.core.store ∧
  match e.visit a.worker with
  | none => t.core.store = s.core.store
  | some v =>
    (∃ choice, e.selection a.worker = some choice ∧
      s.core.Completed a.program choice v.worker t.core) ∧
    t.core.store = v.result.store ∧ v.result.returned.outputs = [] ∧ v.result.returned.events = [] ∧
    ∃ entry, a.base.safe.table.library.procedureAt (a.base.target v.worker) = some entry ∧
      entry.signature = ⟨[]⟩ ∧ entry.effects = a.actionEffects v.worker ∧
      entry.run world s.core.store [] = some (t.core.store, v.result.returned) ∧
      ChangesOnly entry.effects.writes s.core.store t.core.store

theorem Reading.effects_at (permitted : world.Fits) (before : Invariant a.worker a.program s)
    (step : Step a.worker a.program world s pick event t) : a.EffectsAt world s event t := by
  constructor
  · intro reads
    obtain ⟨free, unlocked, _, noAction⟩ := step.outside reads
    exact ⟨a.ownership.1, free, unlocked, noAction⟩
  have projection := step.erase
  have quiet (same : t.core.store = s.core.store) :
      ChangesOnly a.effects.writes s.core.store t.core.store ∧
        t.core.store = s.core.store := ⟨by rw [same]; exact changesOnly_refl _ _, same⟩
  cases selected : event.selection a.worker with
  | none =>
    rw [selected] at projection
    rw [projection.2]
    exact quiet (congrArg StaticTasks.State.store projection.1)
  | some choice =>
    rw [selected] at projection
    cases observed : event.visit a.worker with
    | none =>
      rw [observed] at projection
      exact quiet (StaticTasks.Step.safe projection a.base.safe.checked permitted before.core).2
    | some v =>
      rw [observed] at projection
      obtain ⟨completed, store, outputs, quietBody, entry, found, signature, effects, ran, written⟩ :=
        a.base.safe.release permitted before.core projection
      refine ⟨changesOnly_mono ?_ written, ⟨choice, rfl, completed⟩, store, outputs, quietBody,
        entry, found, signature, effects, ran, written⟩
      intro id member
      rw [effects] at member
      exact List.mem_flatMap.mpr ⟨v.worker, List.mem_finRange _, member⟩

/-- The dispatch accounting counts exactly the visits attributed to the
producer. A direct entry visit is the selected peer's own, and a serviced
visit is the peer's even when the producer owns the processor. -/
def Event.Attributed (w : Worker n) (e : Event n) : Prop :=
  ((e.visit w).map Visit.worker = some w.owner ↔ e.dispatched.isSome = true) ∧
  match e with
  | .service _ i _ => i ≠ w.owner
  | .peer i (some v) => v.worker = i
  | _ => True

theorem Reading.attributed (before : Invariant a.worker a.program s)
    (step : Step a.worker a.program world s pick event t) : event.Attributed a.worker := by
  cases step with
  | peer other action =>
    cases action with
    | @service _ j _ _ held queued =>
      have same := a.base.safe.checked.unique _ _ (a.peer other).2 (before.core.queued _ queued)
      subst j
      simp [held] at queued
    | _ => simp [Event.Attributed, Event.visit, Event.dispatched, Event.accounted, other]
  | @service _ _ i _ _ _ queued =>
    have other : i ≠ a.worker.owner := by
      rintro rfl
      exact a.ordinary (before.core.queued _ queued)
    simp [Event.Attributed, Event.visit, Event.dispatched, Event.accounted, other]
  | _ => simp [Event.Attributed, Event.visit, Event.dispatched, Event.accounted]

theorem Reading.attributions (permitted : world.Fits) (before : Invariant a.worker a.program s)
    (trace : Prefix a.worker a.program world s schedule events t) :
    ∀ e ∈ events, e.Attributed a.worker := by
  induction trace with
  | empty => simp
  | next step _ ih =>
    exact List.forall_mem_cons.mpr
      ⟨a.attributed before step, ih (step.safe a.base.safe.checked permitted before)⟩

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

structure Result (a : Reading r n) (world : World) (events : List (Event n)) (t : State n) : Prop where
  safe : Invariant a.worker a.program t
  schedule : a.period.schedule (events.filterMap Event.sample) (events.filterMap Event.submitted)
  timing : ∀ e ∈ events, e.Timing a.period
  balanced : events.filterMap Event.submitted =
    events.filterMap Event.completed ++ t.inFlight a.worker
  pending : (t.inFlight a.worker).length ≤ 1
  attributed : ∀ e ∈ events, e.Attributed a.worker
  dispatched : events.filterMap Event.submitted =
    events.filterMap Event.dispatched ++ t.pending a.worker false
  queue : t.core.queue.length ≤ 1
  queued : ∀ i ∈ t.core.queue, i ≠ a.worker.owner ∧ a.base.target i = 2
  noQueue : a.base.barrier = none → t.core.queue = []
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
  refine ⟨safe, trace.schedule checked permitted first, trace.timing, trace.balance true, ?_,
    a.attributions permitted first trace, trace.balance false, safe.core.queue_bound checked, ?_, ?_,
    history, quiet, a.prefix_writes permitted first trace, exists_step checked a.ordinary permitted safe⟩
  · unfold State.inFlight State.pending
    split
    · cases t.reg.reached <;> simp
    · decide
  · intro i member
    have other : i ≠ a.worker.owner := by
      rintro rfl
      exact a.ordinary (safe.core.queued _ (StaticTasks.State.mem_queue.mp member))
    exact ⟨other, (a.peer other).1⟩
  · intro ordinary
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i member
    exact (safe.core.procedures ordinary i).1 (StaticTasks.State.mem_queue.mp member)

end Silver.Packages.ProtectedObjects.StaticTasks.Periodic
