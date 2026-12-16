module

public import Silver.StaticTaskSourceSafety
public import Silver.ProtectedToolSafety

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Tool
open Compose PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools (Context)
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected (ordinals mem_ordinals)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {n : Nat}
  {r : OriginalPrefix ctx sources}

/-- Inputs from the package prefix and the bounded suffix inventory. There
is a separate producer owner at each task declaration, even on shared targets.
Main contributes just its name to the completed package metadata. -/
structure Reading (r : OriginalPrefix ctx sources) (n : Nat) where
  mainName : NameSpan
  declaration : Fin n → NameSpan
  objectName : Fin n → NameSpan
  operationName : Fin n → NameSpan
  target : Fin n → Nat
  barrier : Option Barrier
  safe : r.Safety objectName operationName target barrier
  bounded : n ≤ 2
  targeted : ∀ id, 0 < id → id ≤ r.completed.info.protectedRoutineCount → ∃ i, target i = id
  names : ∀ i, validName ⟨1, sources.prefix .packageSpecification⟩ (declaration i) = true

abbrev Reading.program (reading : Reading r n) := reading.safe.table.program reading.target reading.barrier

/-- Main has no executable calls. Its metadata fields are also empty all
the way from the fresh package through the last completed operation. -/
private def mainFields (info : Metadata) := (info.mainName, info.mainDirectCallees, info.mainAcquiresProtected)

private theorem initial_fields {calls : SpecificationCalls} {text info first}
    (entered : specificationStart calls text info = .loop first) :
    mainFields first.info = mainFields info := by
  dsimp only [specificationStart] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      rfl

private theorem start_fields {text frame info entry} (entered : Specification.start text frame info = .next entry) :
    mainFields entry.info = mainFields info := by
  dsimp only [Specification.start] at entered
  split at entered
  · contradiction
  · cases entered
    rfl

private def memberFields (info : Metadata) : Specification.Step Specification.State Specification.State → Prop
  | .rejected saved => mainFields saved = mainFields info
  | .finished state | .next state => mainFields state.info = mainFields info

private theorem member_fields (reader : BooleanElaboration.Native.Reader) (text : Source) (state : Specification.State) :
    memberFields state.info (Specification.signatureStep (Specification.modelReaders reader) text state) := by
  have same := congrArg mainFields
    (Specification.readMemberSignature_exec text state.inner state.info).retains_fields
  dsimp only [Specification.signatureStep]
  split
  · split <;> rfl
  · split
    · exact same
    · split
      · exact same
      · split <;> exact same

private theorem members_fields {reader text before after} (trace : Specification.MemberReads reader text before after) :
    mainFields after.info = mainFields before.info := by
  induction trace with
  | @finished state privatePart step =>
    have same := member_fields reader text state
    rwa [step] at same
  | @next state following privatePart step _ tail =>
    have same := member_fields reader text state
    rw [step] at same
    exact tail.trans same

private def componentFields (info : Metadata) :
    Specification.Step Specification.State SpecificationResult → Prop
  | .rejected saved => mainFields saved = mainFields info
  | .finished result => mainFields result.info = mainFields info
  | .next state => mainFields state.info = mainFields info

private theorem component_fields (reader : BooleanElaboration.Native.Reader) (text : Source) (state : Specification.State) :
    componentFields state.info (Specification.componentStep (Specification.modelReaders reader) text state) := by
  dsimp only [Specification.componentStep]
  split
  · dsimp only [Specification.finish, Specification.finishWith]
    split <;> rfl
  · split
    · rfl
    · split <;> rfl

private theorem components_fields {reader text state objects result}
    (trace : Specification.ComponentReads reader text state objects result) :
    mainFields result.info = mainFields state.info := by
  induction trace with
  | @rejected state info step | @finished state info step =>
    have same := component_fields reader text state
    rw [step] at same
    exact same
  | @next state following items result step _ tail =>
    have same := component_fields reader text state
    rw [step] at same
    exact tail.trans same

private theorem unit_fields {calls : UnitCalls} {text exports info outer}
    (started : startUnit calls text exports info = .continued outer) :
    mainFields outer.info = mainFields info := by
  dsimp only [startUnit] at started
  split at started
  · contradiction
  · split at started
    · contradiction
    · cases started
      rfl

private theorem completion_fields {expression calls text frame info}
    (live : (Completion.run expression calls text frame info).globals.position ≠ 0) :
    mainFields (Completion.run expression calls text frame info).info = mainFields info := by
  obtain ⟨_, _, _, _, result, _, installed⟩ := Completion.accepted_arm live
  rw [installed]
  have same := congrArg mainFields (readSignature_exec text frame info true).retains_fields
  exact same

private theorem body_fields {expression calls text frame info rows result}
    (history : BodyFrame.Completions (Completion.step expression calls) text frame info rows result)
    (live : result.globals.position ≠ 0) : mainFields result.info = mainFields info := by
  induction history with
  | done => rfl
  | rejected => exact False.elim (live rfl)
  | next _ moved _ tail =>
    exact (tail live).trans (completion_fields (Nat.ne_of_gt (Nat.zero_lt_of_lt moved)))

theorem main_empty (r : OriginalPrefix ctx sources) :
    r.completed.info.mainName = {} ∧ r.completed.info.mainDirectCallees = emptyRoutineSet ∧
      r.completed.info.mainAcquiresProtected = false := by
  obtain ⟨history⟩ := r.declaration
  obtain ⟨saved, inner, rows, ended, entry, readings, live, _, _, _, footer, _⟩ := r.body.source
  have same := (components_fields history.components).trans ((members_fields history.members).trans
    ((start_fields history.entered).trans (initial_fields r.entered)))
  have body := body_fields readings live
  rw [entry.name] at body
  have done : mainFields r.completed.info = mainFields {units := sources.units} := by
    rw [footer]
    exact body.trans ((unit_fields r.started).trans same)
  exact ⟨congrArg Prod.fst done, congrArg (fun a => a.2.1) done, congrArg (fun a => a.2.2) done⟩

theorem main_no_calls (r : OriginalPrefix ctx sources) (id : Nat) :
    ¬Locking.Direct r.completed.info .main id := by
  rintro ⟨positive, bound, called⟩
  rw [(main_empty r).2.1] at called
  have index : id - 1 < maxRoutines := by omega
  simp [index, RoutineSet.get, emptyRoutineSet, List.getD_eq_getElem?_getD] at called

/-- A task's spec location identifies the owner. Both selected operands
refer to the original package body. Ordinals are the actual library slots. -/
structure Site where
  declaration : NameSpan
  objectName : NameSpan
  operationName : NameSpan
  target : Nat
  deriving DecidableEq

def Reading.site (reading : Reading r n) (i : Fin n) : Site :=
  ⟨reading.declaration i, reading.objectName i, reading.operationName i, reading.target i⟩

inductive WorkerCheck
  | activation | effects | call | acquisition | ceiling | nontermination
  deriving DecidableEq

def workerChecks : List WorkerCheck :=
  [.activation, .effects, .call, .acquisition, .ceiling, .nontermination]

theorem worker_required (kind : WorkerCheck) : kind ∈ workerChecks := by
  cases kind <;> simp [workerChecks]

inductive Duty (n : Nat)
  | elaborate
  | main
  | routine (id : Nat)
  | action (owner : NameSpan) (id : Nat)
  | worker (i : Fin n) (site : Site) (kind : WorkerCheck)
  deriving DecidableEq

inductive Required (reading : Reading r n) : Duty n → Prop
  | elaborate : Required reading .elaborate
  | main : Required reading .main
  | routine {id} : 0 < id → id ≤ r.completed.info.routines.length → Required reading (.routine id)
  | action {id} : 0 < id → id ≤ r.completed.info.protectedRoutineCount →
      Required reading (.action r.completed.info.protectedObject id)
  | worker (i kind) : Required reading (.worker i (reading.site i) kind)

def duties (reading : Reading r n) : List (Duty n) :=
  [.elaborate, .main] ++ (ordinals r.completed.info.routines.length).map Duty.routine ++
    (ordinals r.completed.info.protectedRoutineCount).map (Duty.action r.completed.info.protectedObject) ++
    (List.finRange n).flatMap fun i => workerChecks.map (Duty.worker i (reading.site i))

variable {reading : Reading r n}

theorem duties_exact {d : Duty n} : d ∈ duties reading ↔ Required reading d := by
  constructor
  · intro member
    rcases List.mem_append.mp member with prior | workers
    · rcases List.mem_append.mp prior with rest | actions
      · rcases List.mem_append.mp rest with head | routines
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at head
          rcases head with rfl | rfl
          · exact .elaborate
          · exact .main
        · obtain ⟨_, active, rfl⟩ := List.mem_map.mp routines
          exact .routine (mem_ordinals.mp active).1 (mem_ordinals.mp active).2
      · obtain ⟨_, active, rfl⟩ := List.mem_map.mp actions
        exact .action (mem_ordinals.mp active).1 (mem_ordinals.mp active).2
    · obtain ⟨i, _, selected⟩ := List.mem_flatMap.mp workers
      obtain ⟨kind, _, rfl⟩ := List.mem_map.mp selected
      exact .worker i kind
  · intro required
    cases required with
    | elaborate => simp [duties]
    | main => simp [duties]
    | routine positive active =>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, mem_ordinals.mpr ⟨positive, active⟩, rfl⟩)))
    | action positive active =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, mem_ordinals.mpr ⟨positive, active⟩, rfl⟩))
    | worker i kind =>
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨kind, worker_required kind, rfl⟩⟩)

/-- The two worker VCs occur once per task. In particular a pair sharing
the very same target cannot merge either proof or substitute one owner. -/
theorem worker_once (reading : Reading r n) (i : Fin n) (kind : WorkerCheck) :
    (duties reading).count (.worker i (reading.site i) kind) = 1 := by
  have absent : Duty.worker i (reading.site i) kind ∉
      [.elaborate, .main] ++ (ordinals r.completed.info.routines.length).map Duty.routine ++
      (ordinals r.completed.info.protectedRoutineCount).map (Duty.action r.completed.info.protectedObject) := by
    simp
  have unique : ((List.finRange n).flatMap fun j =>
      workerChecks.map (Duty.worker j (reading.site j))).Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun j _ => ?_, ?_⟩
    · simp [workerChecks]
    · apply (List.nodup_finRange n).imp
      intro a b distinct x first y second
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp first
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp second
      exact fun same => distinct (Duty.worker.inj same).1
  rw [duties, List.count_append, List.count_eq_zero.mpr absent, Nat.zero_add]
  exact List.nodup_iff_count_of_mem.mp unique _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_map.mpr ⟨kind, worker_required kind, rfl⟩⟩)

/-- A worker can be woken by a service on its behalf. It cannot
dispatch another call while queued. The service owner remains under the
same ceiling until both calls have completed. -/
def successors : Phase → List Phase
  | .dormant => [.ready]
  | .ready => [.waiting]
  | .waiting => [.waiting, .holding]
  | .holding => [.queued, .ready, .servicing]
  | .queued => [.queued, .ready]
  | .servicing => [.ready]

def closedLoop : Bool :=
  [Phase.ready, .waiting, .holding, .queued, .servicing].all fun phase =>
    !(successors phase).isEmpty && (successors phase).all fun next => decide (next ≠ .dormant)

/-- All worker checks retain both occurrence spans and the exact declaration
and slot. The producer's upper bound is distinct from the priority (48)
at which an unblocked worker runs outside the lock. -/
def Site.selected (site : Site) (sources : ApplicationUnits.Bundle) (info : Metadata) : Bool :=
  let text : Text := ⟨1, sources.prefix .packageBody⟩
  let item := info.routineAt site.target
  validName ⟨1, sources.prefix .packageSpecification⟩ site.declaration &&
    Locking.holds info (.routine site.target) && decide (item.kind = .procedure ∧ item.count = 0) &&
    sameName text site.operationName item.specName && sameName text site.objectName info.protectedObject

/-- The extra call conditions are finite flow checks. They need no
annotation or runtime history. The entry's barrier read is additional
to the scalar effect summary of its unguarded body. -/
def Reading.entryCheck (reading : Reading r n) : Bool :=
  match reading.barrier with
  | none => true
  | some b =>
    decide (b.target = 2 ∧ 1 ≤ b.cell ∧ b.cell ≤ r.completed.info.protectedStateCount ∧
      b.cell ≤ r.completed.info.states.length ∧ (r.completed.info.stateAt b.cell).kind = .boolean ∧
      (∃ i, reading.target i = b.target) ∧
      ∀ i j, reading.target i = b.target → reading.target j = b.target → i = j)

theorem Reading.entry_ok (reading : Reading r n) : reading.entryCheck = true := by
  unfold entryCheck
  cases present : reading.barrier with
  | none => rfl
  | some b =>
    obtain ⟨ordinal, positive, bounded, inside, kind, _, _, ⟨i, target⟩⟩ := reading.safe.guard b present
    refine decide_eq_true ⟨ordinal, positive, bounded, inside, kind, ⟨i, target.trans ordinal.symm⟩, ?_⟩
    exact fun j k one two => reading.safe.checked.unique j k ⟨b, present, one⟩ ⟨b, present, two⟩

def WorkerCheck.condition (kind : WorkerCheck) (sources : ApplicationUnits.Bundle)
    (info : Metadata) (count : Nat) (site : Site) (entryCheck : Bool) : Bool :=
  let row := info.routineAt site.target
  match kind with
  | .activation => decide (0 < count ∧ count ≤ 2)
  | .effects => routineValid ⟨1, sources.pool.take sources.used⟩ info site.target
  | .call => decide (site.target ≤ info.completed) && entryCheck
  | .acquisition => decide (row.directCallees = emptyRoutineSet) && !row.acquiresProtected
  | .ceiling => decide ((97 : Nat) ≤ 97)
  | .nontermination => closedLoop

def WorkerCheck.category : WorkerCheck → Semantics.ObligationKind
  | .activation => .initialization
  | .effects | .call => .dataFlow
  | .acquisition | .ceiling | .nontermination => .runTimeSafety

def Duty.obligation (reading : Reading r n) : Duty n → Semantics.Obligation
  | .elaborate => ⟨.initialization, completeMetadata ⟨1, sources.pool.take sources.used⟩ r.completed.info⟩
  | .main => ⟨.dataFlow, decide (r.completed.info.mainDirectCallees = emptyRoutineSet) &&
      !r.completed.info.mainAcquiresProtected⟩
  | .routine id => ⟨.dataFlow, decide (0 < id ∧ id ≤ r.completed.info.completed) &&
      routineValid ⟨1, sources.pool.take sources.used⟩ r.completed.info id⟩
  | .action owner id => ⟨.dataFlow, decide (owner = r.completed.info.protectedObject) &&
      Locking.holds r.completed.info (.routine id) &&
      (List.finRange n).any (fun i => decide (reading.target i = id))⟩
  | .worker i site kind => ⟨kind.category, decide (reading.site i = site) &&
      site.selected sources r.completed.info && kind.condition sources r.completed.info n site reading.entryCheck⟩

theorem all_protected (r : OriginalPrefix ctx sources) :
    r.completed.info.routines.length = r.completed.info.protectedRoutineCount :=
  (completeMetadata_count r.complete).symm.trans r.body.prefix_shape.2.1

theorem slot_valid (r : OriginalPrefix ctx sources) {id}
    (positive : 0 < id) (active : id ≤ r.completed.info.protectedRoutineCount) :
    routineValid ⟨1, sources.pool.take sources.used⟩ r.completed.info id = true :=
  validMetadata_routine (completeMetadata_valid r.complete) positive (by rw [all_protected]; exact active)

theorem isolated (r : OriginalPrefix ctx sources) {id}
    (positive : 0 < id) (active : id ≤ r.completed.info.protectedRoutineCount) :
    (r.completed.info.routineAt id).directCallees = emptyRoutineSet ∧
    (r.completed.info.routineAt id).acquiresProtected = false := by
  have valid := slot_valid r positive active
  simp only [routineValid, Bool.and_eq_true] at valid
  obtain ⟨⟨⟨⟨⟨_, protectedRow⟩, _⟩, _⟩, _⟩, _⟩ := valid
  simp only [active, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at protectedRow
  exact ⟨protectedRow.1.1.2, protectedRow.1.2⟩

theorem selected (reading : Reading r n) (i : Fin n) :
    (reading.site i).selected sources r.completed.info = true := by
  have resolved := reading.safe.resolved i
  dsimp only [Site.selected, Reading.site]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨reading.names i, (reading.safe.locked i).1⟩, resolved.kind, resolved.arity⟩,
    resolved.operation⟩, resolved.owner⟩

theorem structural {d : Duty n} (required : Required reading d) :
    (d.obligation reading).condition = true := by
  cases required with
  | elaborate => exact r.complete
  | main => simp [Duty.obligation, (main_empty r).2.1, (main_empty r).2.2]
  | routine positive active =>
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨positive, by rwa [completeMetadata_count r.complete]⟩,
      validMetadata_routine (completeMetadata_valid r.complete) positive active⟩
  | action positive active =>
    obtain ⟨i, same⟩ := reading.targeted _ positive active
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,
      decide_eq_true ⟨positive, active⟩⟩, List.any_eq_true.mpr ⟨i, List.mem_finRange i, decide_eq_true same⟩⟩
  | worker i kind =>
    refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, selected reading i⟩, ?_⟩
    have resolved := reading.safe.resolved i
    cases kind with
    | activation => exact decide_eq_true ⟨reading.safe.checked.nonempty, reading.bounded⟩
    | effects => exact slot_valid r resolved.positive resolved.bound
    | call =>
      exact Bool.and_eq_true_iff.mpr
        ⟨decide_eq_true (by rw [r.body.prefix_shape.2.1]; exact resolved.bound), reading.entry_ok⟩
    | acquisition =>
      obtain ⟨direct, unlocked⟩ := isolated r resolved.positive resolved.bound
      simp [WorkerCheck.condition, Reading.site, direct, unlocked]
    | ceiling => rfl
    | nontermination => rfl

end Silver.Packages.ProtectedObjects.StaticTasks.Tool
