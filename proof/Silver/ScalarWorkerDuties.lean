module

public import Silver.ScalarWorkerCalls

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open PackageBindings Predicate ApplicationUnits
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open StaticTasks.Tool (WorkerCheck workerChecks worker_required)
open ScalarProcedures (World)

variable {ctx : Context} {sources : Bundle}

namespace Inventory
variable (a : Inventory ctx sources)

/-- A component check comes from its original initializer. Every action
group is included exactly where that body completed. The ordinary function
is fourth, after all three groups, even when its argument is unused. -/
def elaboration : a.prefix.Elaboration Bindings.emptyValues [] false :=
  Classical.choice (a.prefix.elaborate Bindings.emptyValues [] false)

def checks : List Check := a.elaboration.checks a.table ++ a.helper.compute.checks

theorem fragment : ∀ check ∈ a.checks, check.InFragment := by
  intro check member
  rcases List.mem_append.mp member with earlier | last
  · exact a.elaboration.fragment a.table check earlier
  · exact a.helper.checked.fragment check last

theorem valid_slot (i : Fin 4) :
    routineValid ⟨1, sources.pool.take sources.used⟩ a.original.completed.info (i.val + 1) = true :=
  validMetadata_routine (completeMetadata_valid a.complete) (Nat.succ_pos _)
    (by rw [(roles a).2.routineCount]; exact i.isLt)

/-- Keep the occurrence list, the original checked body and its complete
contract together. A successful transfer cannot skip a group or use an
action belonging to the other task. -/
def Operation (i : Fin 3) : Prop :=
  let id := i.val + 1
  let t := a.table
  let r := a.prefix
  (∃ j, id ∈ a.calls j) ∧
    Locking.holds a.original.completed.info (.routine id) = true ∧
    (∀ next, ¬Locking.Direct a.original.completed.info (.routine id) next) ∧
    ∃ body row group, t.operations[i.val]? = some body ∧ t.rows[i.val]? = some row ∧
      t.groups[i.val]? = some group ∧ row.result.info.completed = id ∧
      r.protectedBody.info.routineAt id = row.result.info.routineAt id ∧
      ActionRuntime.FromRow (.packed sources .packageBody) r.calls r.locals
        (sources.prefix .packageSpecification) r.spec [] row body group ∧
      (∀ c ∈ group, c ∈ a.checks ∧ c.Valid ∧ c.discharge = true) ∧
      body.signature = (r.signature.info.routineAt id).signature r.signature.info ∧
      body.effects = (r.protectedBody.info.routineAt id).effects r.protectedBody.info ∧
      CheckedAction r.spec.info.stateSchema body ∧
      ActionRuntime.Slot t.library r.spec.info.stateSchema id body

theorem caller (id : Nat) (low : 0 < id) (high : id ≤ 4) : ∃ i, id ∈ a.calls i := by
  by_cases first : id = 1
  · exact ⟨a.program.feeder, by simp [a.actual_calls.2, first]⟩
  refine ⟨a.program.worker, ?_⟩
  simp only [a.actual_calls.1, List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem operation (i : Fin 3) : a.Operation i := by
  have active : i.val + 1 ≤ 3 := i.isLt
  have held : Locking.holds a.original.completed.info (.routine (i.val + 1)) = true :=
    decide_eq_true ⟨Nat.succ_pos _, by rw [(roles a).2.protectedCount]; exact active⟩
  obtain ⟨body, found, signature⟩ := a.table.slot (i.val+1) (Nat.succ_pos _) active
  have effects := (a.table.signature_effects found).2
  simp only [Packages.lookupRoutine, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at found
  obtain ⟨checked, slot, row, group, rowAt, groupAt, ordinal, same, source⟩ :=
    a.table.entries i.val body found
  refine ⟨a.caller _ (Nat.succ_pos _) (by omega), held, a.no_nested _, body, row, group, found,
    rowAt, groupAt, ordinal, same, source, ?_, signature.trans (a.prefix.preserved _), effects, checked, slot⟩
  intro check member
  have present : check ∈ a.checks := List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatten.mpr ⟨group, List.mem_iff_getElem?.mpr ⟨_, groupAt⟩, member⟩))
  exact ⟨present, Check.fragment_valid (a.fragment check present), Check.fragment_discharge (a.fragment check present)⟩

end Inventory

inductive Duty
  | elaborate | main
  | routine (index : Fin 4)
  | action (index : Fin 3)
  | worker (index : Fin 2) (kind : WorkerCheck)
  deriving DecidableEq

/-- Declaration order fixes all indices. Three protected operations and
the function have separate routine checks. Each task has its own ceiling
and persistent-loop check. -/
def duties : List Duty :=
  [.elaborate, .main] ++ (List.finRange 4).map Duty.routine ++ (List.finRange 3).map Duty.action ++
    (List.finRange 2).flatMap fun i => workerChecks.map (Duty.worker i)

theorem duties_exact (d : Duty) : d ∈ duties := by
  cases d <;> simp [duties, worker_required]

theorem unique : duties.Nodup := by decide +kernel

variable (a : Inventory ctx sources)

def workerCondition (i : Fin 2) : WorkerCheck → Bool
  | .activation => decide (a.original.workers.length = 2)
  | .call => decide (a.calls i = if i = a.program.worker then [2,4,3] else [1])
  | .effects => actions (sources.prefix .packageBody) a.original.completed.info
  | .acquisition => decide (a.original.completed.info.protectedRoutineCount = 3)
  -- The generated comparison uses Priority'Last on both sides.
  -- The actual priority change on acquisition is checked separately.
  | .ceiling => decide ((97 : Nat) ≤ 97)
  | .nontermination => decide ((a.member i).timing = {})

def Duty.obligation : Duty → Semantics.Obligation
  | .elaborate => ⟨.initialization, completeMetadata ⟨1, sources.pool.take sources.used⟩ a.original.completed.info⟩
  | .main => ⟨.dataFlow, decide (a.original.completed.info.mainDirectCallees = emptyRoutineSet) &&
      !a.original.completed.info.mainAcquiresProtected⟩
  | .routine i => ⟨.dataFlow,
      routineValid ⟨1, sources.pool.take sources.used⟩ a.original.completed.info (i.val + 1)⟩
  | .action i => ⟨.dataFlow, Locking.holds a.original.completed.info (.routine (i.val+1)) &&
      (List.finRange 2).any fun j => decide (i.val+1 ∈ a.calls j)⟩
  | .worker i kind => ⟨kind.category, workerCondition a i kind⟩

theorem discharged (d : Duty) : (d.obligation a).condition = true := by
  cases d with
  | elaborate => exact a.complete
  | main => exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a.prefix.main_empty.2.1,
      by have h : a.original.completed.info.mainAcquiresProtected = false := a.prefix.main_empty.2.2; rw [h]; rfl⟩
  | routine i => exact a.valid_slot i
  | action i =>
    obtain ⟨⟨j, member⟩, lock, _⟩ := a.operation i
    exact Bool.and_eq_true_iff.mpr ⟨lock, List.any_eq_true.mpr ⟨j, List.mem_finRange j, decide_eq_true member⟩⟩
  | worker i kind =>
    change workerCondition a i kind = true
    cases kind with
    | activation => exact decide_eq_true (roles a).2.two
    | effects => exact a.original.checked
    | acquisition => exact decide_eq_true (roles a).2.protectedCount
    | ceiling => rfl
    | nontermination => exact decide_eq_true (a.bound i).untimed
    | call =>
      rcases a.program.orders.2.2.2 i with rfl | rfl
      · simp [workerCondition, a.actual_calls.1]
      · simp [workerCondition, a.actual_calls.2, Ne.symm a.program.orders.1]

def WorkerValid (i : Fin 2) : WorkerCheck → Prop
  | .activation => ∀ world locals, ∃ next,
      Step a.program world (a.program.initialWith locals) (a.program.resolve (.worker i)) none next ∧
      next ≠ a.program.initialWith locals
  | .call => StaticTasks.ScalarReader.Bound (sources.prefix .packageBody) a.original.completed.info
      a.original.names (a.member i) ∧
      (∀ id, a.Reaches (.worker i) id ↔ id ∈ a.calls i) ∧
      (a.Reaches (.worker i) 2 ↔ i = a.program.worker)
  | .effects => ∀ (world : World), world.Fits → ∀ s event t, Safe a.program s →
      Step a.program world s (a.program.resolve (.worker i)) event t →
      Safe a.program t ∧ t.worker.Fits a.program t.locals
  | .ceiling =>
    let choice := a.program.resolve (.worker i)
    (97 : Nat) ≤ 97 ∧ (48 : Nat) ≤ 97 ∧
      ∀ s : State, s.priority choice ≤ 97 ∧ (s.Owns choice → s.priority choice = 97)
  | .acquisition =>
    let choice := a.program.resolve (.worker i)
    ∀ world s event t, Step a.program world s choice event t → ¬s.Owns choice → t.Owns choice →
      s.Free ∧ event = none ∧ s.store = t.store ∧ s.locals = t.locals ∧
      s.priority choice = 48 ∧ t.priority choice = 97
  | .nontermination => ∀ (world : World), world.Fits → ∀ s, Safe a.program s →
      ∃ event t, Step a.program world s (a.program.resolve (.worker i)) event t ∧ Safe a.program t

theorem worker_safe (i : Fin 2) (kind : WorkerCheck) : WorkerValid a i kind := by
  cases kind with
  | activation =>
    intro world locals
    rcases a.program.orders.2.2.2 i with rfl | rfl
    · rw [a.program.orders.2.1]
      exact ⟨_, .activateWorker rfl, fun h => by cases congrArg State.worker h⟩
    · rw [a.program.orders.2.2.1]
      exact ⟨_, .activateFeeder rfl, fun h => by cases congrArg State.feeder h⟩
  | call =>
    refine ⟨a.bound i, ?_, ?_⟩
    · intro id
      simp [a.direct]
    · simp [a.sole_caller]
  | effects =>
    intro world permitted s event t safe step
    have next := (step.safe a.safety.checked permitted safe).1
    exact ⟨next, next.initialized⟩
  | acquisition => exact fun _ _ _ _ step => step.acquired
  | ceiling =>
    refine ⟨by decide, by decide, ?_⟩
    intro s
    cases a.program.resolve (.worker i) with
    | worker => cases h : s.worker <;> simp [State.priority, State.Owns, Worker.Owns, h]
    | feeder => cases h : s.feeder <;> simp [State.priority, State.Owns, Feeder.Owns, h]
    | environment => simp [State.priority, State.Owns]
  | nontermination =>
    intro world permitted s safe
    obtain ⟨event, t, step⟩ := a.safety.checked.step permitted safe (a.program.resolve (.worker i))
    exact ⟨event, t, step, (step.safe a.safety.checked permitted safe).1⟩

def Duty.Valid : Duty → Prop
  | .elaborate => ∀ strings input flag, Nonempty (a.prefix.Elaboration strings input flag)
  | .main => (∀ id, ¬a.Reaches .main id) ∧
      ∀ world s event t, Step a.program world s .environment event t →
        event = none ∧ s.store = t.store ∧ s.worker = t.worker ∧ s.feeder = t.feeder ∧
          (s.MainEnabled → t.mainReturned = true)
  | .routine i => (∀ next, ¬a.Reaches (.routine (i.val+1)) next) ∧
      (∃ j, i.val+1 ∈ a.calls j) ∧
      if h : i.val < 3 then a.Operation ⟨i.val,h⟩ else
        i.val = 3 ∧ a.helper.compute.Checked ∧
          ∀ x, Integer.InRange x → ∃ y, a.program.Evaluates x y ∧ Integer.InRange y
  | .action i => a.Operation i
  | .worker i kind => WorkerValid a i kind

theorem semantic (d : Duty) : d.Valid a := by
  cases d with
  | elaborate => exact a.prefix.elaborate
  | main =>
    refine ⟨fun id => by simp [a.direct], ?_⟩
    intro world s event t step
    cases step with
    | main => exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl⟩
    | await blocked => exact ⟨rfl,rfl,rfl,rfl,fun e => (blocked e).elim⟩
  | routine i =>
    refine ⟨fun next => by simp [a.direct], a.caller _ (Nat.succ_pos _) i.isLt, ?_⟩
    split
    · exact a.operation _
    · exact ⟨by omega, a.helper.checked, a.safety.function⟩
  | action i => exact a.operation i
  | worker i kind => exact worker_safe a i kind

def obligations (scalar : List Check) (extra : List Duty) :=
  scalar.map Check.toObligation ++ extra.map (Duty.obligation a)

def Finished (work : List Semantics.Obligation) : Prop :=
  Semantics.discharge work = true ∧
    ∃ steps, steps ≤ work.length + 1 ∧ Semantics.DischargeSteps work true steps

theorem discharge {scalar : List Check} (extra : List Duty) (covered : ∀ c ∈ scalar, c.InFragment) :
    Finished (obligations a scalar extra) := by
  have checked : Semantics.discharge (obligations a scalar extra) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    rcases List.mem_append.mp member with left | right
    · obtain ⟨c, present, rfl⟩ := List.mem_map.mp left
      exact Check.fragment_discharge (covered c present)
    · obtain ⟨d, _, rfl⟩ := List.mem_map.mp right
      exact discharged a d
  obtain ⟨steps, bound, stepsTaken⟩ := Semantics.discharge_terminates (obligations a scalar extra)
  rw [checked] at stepsTaken
  exact ⟨checked, steps, bound, stepsTaken⟩

theorem complete :
    Finished (obligations a a.checks duties) ∧ (∀ c ∈ a.checks, c.Valid) ∧
    duties.Nodup ∧ ∀ d, d ∈ duties ∧ d.Valid a :=
  ⟨discharge a duties a.fragment, fun c present => Check.fragment_valid (a.fragment c present),
    unique, fun d => ⟨duties_exact d, semantic a d⟩⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
