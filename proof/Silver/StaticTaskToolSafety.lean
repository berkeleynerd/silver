module

public import Silver.StaticTaskToolDomain
public import Silver.ProtectedToolSafety
public import Silver.StaticTaskQueueExamples

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Tool
open PackageBindings
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {n : Nat}
  {r : OriginalPrefix ctx sources}

/-- Fix one complete source inventory before generation. Component
declarations are static. Initialization from every other argument binding
and input is covered independently by the elaboration duty. -/
def Reading.elaboration (_reading : Reading r n) : r.Elaboration Bindings.emptyValues [] false :=
  Classical.choice (r.elaborate Bindings.emptyValues [] false)

def Reading.checks (reading : Reading r n) : List Predicate.Check :=
  reading.elaboration.checks reading.safe.table

theorem Reading.fragment (reading : Reading r n) :
    ∀ check ∈ reading.checks, check.InFragment :=
  reading.elaboration.fragment reading.safe.table

/-- This is the installed operation with its complete group of obligations.
A repeated target has one body, one effect mask and one group. -/
def OperationSafe (reading : Reading r n) (id : Nat) : Prop :=
  let table := reading.safe.table
  let info := r.completed.info
  let schema := r.spec.info.stateSchema
  (∃ i, reading.target i = id) ∧ Locking.holds info (.routine id) = true ∧
  (∀ next, ¬Locking.Direct info (.routine id) next) ∧
  ∃ body row group, Packages.lookupRoutine table.operations id = some body ∧
    Packages.lookupRoutine table.rows id = some row ∧ Packages.lookupRoutine table.groups id = some group ∧
    row.result.info.completed = id ∧ info.routineAt id = row.result.info.routineAt id ∧
    ActionRuntime.FromRow (.packed sources .packageBody) r.calls r.locals (sources.prefix .packageSpecification)
      r.spec [] row body group ∧
    (∀ check ∈ group, check ∈ reading.checks ∧ check.Valid ∧ check.discharge = true) ∧
    body.signature = .procedure ⟨[]⟩ ∧ body.signature = (info.routineAt id).signature info ∧
    body.effects = (info.routineAt id).effects info ∧ CheckedAction schema body ∧
    Protected.Transfer schema body ∧
    ∃ entry, table.library.procedureAt id = some entry ∧ entry.signature = ⟨[]⟩ ∧
      entry.effects = body.effects ∧ entry.run = body.dispatch schema ∧ entry.Valid info.stateSchema

theorem operation_safe (reading : Reading r n) {id} (positive : 0 < id)
    (active : id ≤ r.completed.info.protectedRoutineCount) : OperationSafe reading id := by
  obtain ⟨i, called⟩ := reading.targeted id positive active
  obtain ⟨body, found, signature⟩ := reading.safe.table.procedure (reading.safe.resolved i)
  have locked := reading.safe.locked i
  rw [called] at found locked
  have summary := reading.safe.table.signature_effects found
  dsimp only [OperationSafe]
  refine ⟨⟨i, called⟩, locked.1, locked.2, body, ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simp only [Packages.lookupRoutine, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at found ⊢
  obtain ⟨checked, slot, row, group, original, collected, completed, same, source⟩ :=
    reading.safe.table.entries k body found
  have installed := slot.procedure
  rw [ScalarFunctions.Occurrence.Mixed.PackageBody.Body.procedureEntry, signature] at installed
  refine ⟨row, group, found, original, collected, completed, same, source, ?_, signature, summary.1,
    summary.2, checked, Protected.transfer r.schema checked,
    _, installed, rfl, rfl, rfl, reading.safe.table.ready.validProcedures _ _ installed⟩
  intro check member
  have present : check ∈ reading.checks := List.mem_append_right _ (List.mem_flatten.mpr
    ⟨group, List.mem_iff_getElem?.mpr ⟨k, collected⟩, member⟩)
  have fragment := reading.fragment check present
  exact ⟨present, Predicate.Check.fragment_valid fragment, Predicate.Check.fragment_discharge fragment⟩

/-- The first attempt reaches the loop head or the entry queue solely
according to the initializer fold. No scheduling of a peer is needed. -/
def FirstAttempt (reading : Reading r n) (i : Fin n) (world : World) : Prop :=
  let p := reading.program
  (p.Open i p.initial.store →
    ∃ result, Prefix p world p.initial (firstFour i) [⟨i, result⟩]
      (p.initial.update i .ready result.store)) ∧
  (¬p.Open i p.initial.store →
    Prefix p world p.initial (firstFour i) [] (p.initial.update i .queued p.initial.store))

theorem first_attempt (reading : Reading r n) (i : Fin n) {world : World} (permitted : world.Fits) :
    FirstAttempt reading i world :=
  ⟨reading.safe.checked.first_visit permitted, Program.first_queued⟩

/-- Preserve the four-selection result for every ordinary procedure,
including both workers of a shared-target program. -/
theorem first_visit (reading : Reading r n) (i : Fin n) {world : World} (permitted : world.Fits)
    (ordinary : ¬reading.program.Entry i) :
    ∃ result final, Prefix reading.program world reading.program.initial
      [.worker i, .worker i, .worker i, .worker i] [⟨i, result⟩] final := by
  obtain ⟨result, run⟩ := (first_attempt reading i permitted).1
    (fun b present target => (ordinary ⟨b, present, target⟩).elim)
  exact ⟨result, _, run⟩

theorem worker_step {p : Program n} {world s i event t}
    (step : Step p world s (.worker i) event t) :
    t.phase i ∈ successors (s.phase i) := by
  cases step with
  | activate start | submit start | wait start | acquire start | enqueue start
  | blocked start | release start | retain start | service start =>
    simp [State.update, start, successors]

theorem main_step {p : Program n} {world s event t}
    (step : Step p world s .environment event t) :
    event = none ∧ t.store = s.store ∧ t.phase = s.phase ∧
    (s.MainEnabled → t.mainReturned = true) ∧ (¬s.MainEnabled → t = s) := by
  cases step with
  | main enabled => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => (h enabled).elim⟩
  | await blocked => exact ⟨rfl, rfl, rfl, fun h => (blocked h).elim, fun _ => rfl⟩

/-- The operational meaning of each task-owned duty. The nontermination
property requires closure of the actual transition relation, including a
blocked worker, independent of scheduling fairness. -/
def WorkerCheck.Valid (reading : Reading r n) (i : Fin n) : WorkerCheck → Prop
  | .activation =>
    0 < n ∧ n ≤ 2 ∧ reading.program.initial.phase i = .dormant ∧
    ∀ world, Step reading.program world reading.program.initial (.worker i) none
      (reading.program.initial.update i .ready reading.program.initial.store)
  | .call =>
    Resolved ⟨1, sources.prefix .packageBody⟩ r.spec.info (reading.objectName i)
      (reading.operationName i) (reading.target i) ∧
    Resolved ⟨1, sources.prefix .packageBody⟩ r.completed.info (reading.objectName i)
      (reading.operationName i) (reading.target i) ∧
    reading.entryCheck = true ∧
    (∀ (world : World), world.Fits → FirstAttempt reading i world) ∧
    (∀ s, Safe reading.program s → s.queue.length ≤ 1) ∧
    ∀ world s event t, Step reading.program world s (.worker i) event t →
      s.phase i = .ready → t.phase i = .waiting ∧ t.store = s.store ∧ event = none
  | .effects =>
    OperationSafe reading (reading.target i) ∧
    ∀ (world : World), world.Fits → ∀ s t pick result, Safe reading.program s →
      Step reading.program world s pick (some ⟨i, result⟩) t →
      s.Completed reading.program pick i t ∧ t.store = result.store ∧
      result.returned.outputs = [] ∧ result.returned.events = [] ∧
      ∃ entry, reading.safe.table.library.procedureAt (reading.target i) = some entry ∧
        entry.signature = ⟨[]⟩ ∧ entry.effects = (r.completed.info.routineAt (reading.target i)).effects r.completed.info ∧
        entry.run world s.store [] = some (t.store, result.returned) ∧
        ChangesOnly entry.effects.writes s.store t.store
  | .acquisition =>
    Locking.holds r.completed.info (.routine (reading.target i)) = true ∧
    (∀ next, ¬Locking.Direct r.completed.info (.routine (reading.target i)) next) ∧
    ∀ world s t, Step reading.program world s (.worker i) none t → t.phase i = .holding →
      s.phase i = .waiting ∧ s.Free ∧ t.store = s.store
  | .ceiling =>
    (97 : Nat) ≤ 97 ∧ (48 : Nat) ≤ 97 ∧
    (∀ world s t, Step reading.program world s (.worker i) none t → t.phase i = .holding →
      OriginalPrefix.workerPriority s i ≤ 97 ∧ OriginalPrefix.workerPriority t i = 97) ∧
    ∀ s : State n, s.phase i = .servicing → OriginalPrefix.workerPriority s i = 97
  | .nontermination =>
    closedLoop = true ∧
    (∀ world s event t, Step reading.program world s (.worker i) event t →
      t.phase i ∈ successors (s.phase i)) ∧
    (∀ world s choices visits t, Prefix reading.program world s choices visits t →
      s.phase i ≠ .dormant → t.phase i ≠ .dormant) ∧
    ∀ (world : World), world.Fits → ∀ s, Safe reading.program s →
      ∃ event t, Step reading.program world s (.worker i) event t

theorem worker_safe (reading : Reading r n) (i : Fin n) (kind : WorkerCheck) :
    kind.Valid reading i := by
  cases kind with
  | activation =>
    exact ⟨reading.safe.checked.nonempty, reading.bounded, rfl, fun _ => .activate rfl⟩
  | call =>
    refine ⟨reading.safe.original i, reading.safe.resolved i, reading.entry_ok,
      fun _ => first_attempt reading i, fun _ safe => safe.queue_bound reading.safe.checked, ?_⟩
    intro world s event t step ready
    cases step with
    | activate start | wait start | acquire start | enqueue start | blocked start
    | release start | retain start | service start => simp [ready] at start
    | submit _ => exact ⟨by simp [State.update], rfl, rfl⟩
  | effects =>
    have selected := reading.safe.resolved i
    refine ⟨operation_safe reading selected.positive selected.bound, ?_⟩
    intro world permitted s t pick result before step
    exact reading.safe.release permitted before step
  | acquisition =>
    refine ⟨(reading.safe.locked i).1, (reading.safe.locked i).2, ?_⟩
    intro world s t step held
    obtain ⟨waiting, free, preserved, _⟩ := reading.safe.acquisition step held
    exact ⟨waiting, free, preserved⟩
  | ceiling =>
    refine ⟨Nat.le_refl _, Locking.linux_priority, ?_, ?_⟩
    · intro world s t step held
      obtain ⟨_, _, _, bounded, atCeiling, _⟩ := reading.safe.acquisition step held
      exact ⟨bounded, atCeiling⟩
    · intro s held
      simp [OriginalPrefix.workerPriority, held]
  | nontermination =>
    exact ⟨rfl, fun _ _ _ _ => worker_step, fun _ _ _ _ _ run => (run.persistent i).1,
      fun _ permitted _ before => reading.safe.checked.step permitted before (.worker i)⟩

def Duty.Valid (reading : Reading r n) : Duty n → Prop
  | .elaborate =>
    Safe reading.program reading.program.initial ∧
      ∀ strings input flag, ∃ e : r.Elaboration strings input flag,
        Specification.loadOrderedComponents strings input flag 1 e.values
          ⟨Integer.emptyStore, Boolean.emptyStore⟩ e.readings = reading.program.initial.store ∧
          OriginalPrefix.Discharged (e.checks reading.safe.table)
  | .main =>
    r.completed.info.mainAcquiresProtected = false ∧ (∀ id, ¬Locking.Direct r.completed.info .main id) ∧
    ∀ world s event t, Step reading.program world s .environment event t →
      event = none ∧ t.store = s.store ∧ t.phase = s.phase ∧
      (s.MainEnabled → t.mainReturned = true) ∧ (¬s.MainEnabled → t = s)
  | .routine id => OperationSafe reading id
  | .action owner id => owner = r.spec.info.protectedObject ∧ OperationSafe reading id
  | .worker i site kind => site = reading.site i ∧ kind.Valid reading i

variable {reading : Reading r n}

theorem semantic {d : Duty n} (required : Required reading d) : d.Valid reading := by
  cases required with
  | elaborate => exact ⟨reading.safe.checked.initial, reading.safe.initialized⟩
  | main => exact ⟨(main_empty r).2.2, main_no_calls r, fun _ _ _ _ => main_step⟩
  | routine positive active => exact operation_safe reading positive (by rwa [← all_protected])
  | action positive active => exact ⟨r.owner, operation_safe reading positive active⟩
  | worker i kind => exact ⟨rfl, worker_safe reading i kind⟩

def inventory (reading : Reading r n) (checks : List Predicate.Check) (extra : List (Duty n)) :=
  checks.map Predicate.Check.toObligation ++ extra.map (Duty.obligation reading)

theorem discharge {checks : List Predicate.Check} {extra : List (Duty n)}
    (scalar : ∀ check ∈ checks, check.InFragment)
    (required : ∀ d ∈ extra, Required reading d) :
    Protected.Finished (inventory reading checks extra) := by
  apply Protected.finished
  apply (Semantics.discharge_iff _).mpr
  intro check member
  rcases List.mem_append.mp member with basic | extended
  · obtain ⟨item, present, rfl⟩ := List.mem_map.mp basic
    exact Predicate.Check.fragment_discharge (scalar item present)
  · obtain ⟨d, present, rfl⟩ := List.mem_map.mp extended
    exact structural (required d present)

/-- Every source occurrence and every structural check discharges before
any allowance for external pruning, refinement or reordering. -/
theorem complete (reading : Reading r n) :
    Protected.Finished (inventory reading reading.checks (duties reading)) ∧
    (∀ check ∈ reading.checks, check.Valid) ∧
    ∀ d, Required reading d → d ∈ duties reading ∧ d.Valid reading :=
  ⟨discharge reading.fragment (fun _ present => duties_exact.mp present),
    fun _ present => Predicate.Check.fragment_valid (reading.fragment _ present),
    fun _ required => ⟨duties_exact.mpr required, semantic required⟩⟩

/-- Extend the package call graph by actual task callers. Workers never
share the environment's identity. The point of a worker edge is the
procedure ordinal recovered from its two call operands. -/
inductive Caller (n : Nat)
  | main
  | routine (id : Nat)
  | worker (i : Fin n)

def Edge (reading : Reading r n) : Caller n → Nat → Prop
  | .main, id => Locking.Direct r.completed.info .main id
  | .routine owner, id => Locking.Direct r.completed.info (.routine owner) id
  | .worker i, id => reading.target i = id

theorem edges {caller id} : Edge reading caller id ↔
    ∃ i, caller = .worker i ∧ reading.target i = id := by
  constructor
  · intro edge
    cases caller with
    | main => exact False.elim (main_no_calls r id edge)
    | routine owner =>
      have active : 0 < owner ∧ owner ≤ r.completed.info.routines.length := ⟨edge.1, edge.2.1⟩
      rw [all_protected] at active
      have locked : Locking.holds r.completed.info (.routine owner) = true := decide_eq_true active
      exact False.elim (Locking.protected_cannot_call r.complete locked edge)
    | worker i => exact ⟨i, rfl, edge⟩
  · rintro ⟨i, rfl, selected⟩
    exact selected

theorem acquisitions {caller id} (edge : Edge reading caller id) :
    (∃ i, caller = .worker i ∧ (reading.site i).target = id ∧
      Required reading (.worker i (reading.site i) .call) ∧
      Required reading (.worker i (reading.site i) .acquisition)) ∧
    OperationSafe reading id ∧ ∀ next, ¬Edge reading (.routine id) next := by
  obtain ⟨i, rfl, rfl⟩ := edges.mp edge
  have resolved := reading.safe.resolved i
  exact ⟨⟨i, rfl, rfl, .worker .., .worker ..⟩,
    operation_safe reading resolved.positive resolved.bound, (reading.safe.locked i).2⟩

/-- The transitive closure is taken over *potential* calls. It also
contains paths beginning at Main and at routines if they have any edges. -/
inductive Reaches (reading : Reading r n) : Caller n → Nat → Prop
  | direct {caller id} (edge : Edge reading caller id) : Reaches reading caller id
  | via {caller next id} (head : Edge reading caller next)
      (tail : Reaches reading (.routine next) id) : Reaches reading caller id

theorem path_is_direct {caller id} (path : Reaches reading caller id) : Edge reading caller id := by
  induction path with
  | direct edge => exact edge
  | via head _ tail => exact ((acquisitions head).2.2 _ tail).elim

/-- Every possible caller of the entry, including through an intermediate
routine or from Main, equals the one statically identified worker. Queue
service adds no new call edge. -/
theorem entry_caller {b : Barrier} (present : reading.barrier = some b) :
    ∃ i, Reaches reading (.worker i) b.target ∧
      ∀ caller, Reaches reading caller b.target → caller = .worker i := by
  obtain ⟨ordinal, _, _, _, _, _, _, ⟨i, called⟩⟩ := reading.safe.guard b present
  have target := called.trans ordinal.symm
  refine ⟨i, .direct target, ?_⟩
  intro caller path
  obtain ⟨j, rfl, other⟩ := edges.mp (path_is_direct path)
  exact congrArg Caller.worker (reading.safe.checked.unique j i ⟨b, present, other⟩ ⟨b, present, target⟩)

end Silver.Packages.ProtectedObjects.StaticTasks.Tool
