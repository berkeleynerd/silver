module

public import Silver.ProtectedCurrentActions
public import Silver.ProtectedLockGraph

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects

/-- Each step runs the same interpreter. Extending the checked schema with
ordinary declarations therefore cannot change the observations or final store. -/
theorem History.same_execution {first second world operations before requests left right a b}
    (one : History first world operations before requests left a)
    (two : History second world operations before requests right b) : left = right ∧ a = b := by
  induction one generalizing right b with
  | empty => cases two; exact ⟨rfl, rfl⟩
  | @call before request observation requests observations final step _ ih =>
    cases two with
    | @call _ _ other _ _ _ parallel tail =>
      obtain ⟨_, found, ran, _⟩ := step.performed
      obtain ⟨_, selected, evaluated, _⟩ := parallel.performed
      cases Option.some.inj (found.symm.trans selected)
      have same : observation = other := by
        have pair := Option.some.inj (ran.symm.trans evaluated)
        cases observation
        cases other
        cases pair
        rfl
      cases same
      obtain ⟨equal, stores⟩ := ih tail
      exact ⟨congrArg (observation :: ·) equal, stores⟩

end Silver.Packages.ProtectedObjects

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Packages Packages.ProtectedObjects
open ScalarProcedures (World)
open Occurrence.Mixed.PackageBody (Body)
open ProtectedObjects.Initialization

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

namespace Reading

theorem schema_valid (reading : Reading ctx sources) :
    reading.program.body.info.stateSchema.Valid :=
  reading.program.body.info.stateSchema_valid (reading.program.native_domains reading.valid).2.2
    (PackageBindings.completeMetadata_valid reading.program.complete)

theorem component_prefix (reading : Reading ctx sources) :
    reading.program.specification.info.stateSchema <+: reading.program.body.info.stateSchema := by
  apply PackageBindings.Metadata.stateSchema_prefix
  rw [reading.program.states]
  exact ⟨_, rfl⟩

theorem component_valid (reading : Reading ctx sources) :
    reading.program.specification.info.stateSchema.Valid :=
  PackageBindings.Metadata.stateSchema_valid_of_prefix
    (by rw [reading.program.states]; exact ⟨_, rfl⟩) reading.schema_valid

namespace ActionTable
variable {reading : Reading ctx sources}

/-- Every selected ordinal has a source row and a checked body, even without
a path to that ordinal from Main. -/
theorem selected (table : reading.ActionTable) {id body}
    (found : lookupRoutine table.operations id = some body) :
    ∃ row group, lookupRoutine table.rows id = some row ∧ lookupRoutine table.groups id = some group ∧
      reading.ActionEntry id row body group := by
  have positive := (lookupRoutine_before found).1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  simp only [lookupRoutine, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at found ⊢
  exact table.entries k body found

theorem checked (table : reading.ActionTable) (id body)
    (found : lookupRoutine table.operations id = some body) :
    CheckedAction reading.program.specification.info.stateSchema body := by
  obtain ⟨_, _, _, _, entry⟩ := table.selected found
  exact entry.checked

theorem checked_full (table : reading.ActionTable) (id body)
    (found : lookupRoutine table.operations id = some body) :
    CheckedAction reading.program.body.info.stateSchema body := by
  obtain ⟨ordinary, appended⟩ := reading.component_prefix
  have valid := reading.schema_valid
  rw [← appended] at valid ⊢
  exact (table.checked id body found).append_ordinary valid

/-- The complete signature and read/write mask at each callable action slot
are the ones stored in the final body metadata seen by Main. -/
theorem signature_effects (table : reading.ActionTable) {id body}
    (found : lookupRoutine table.operations id = some body) :
    let info := reading.program.body.info
    id ≤ info.completed ∧ body.signature = (info.routineAt id).signature info ∧
      body.effects = (info.routineAt id).effects info := by
  obtain ⟨positive, active⟩ := lookupRoutine_before found
  have installed : lookupRoutine reading.original.inventory.library.effects id =
      some (ActionRuntime.summary body) := by
    obtain ⟨ordinary, appended⟩ := table.summaries
    rw [← appended]
    simp only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte] at found ⊢
    have index : id - 1 < (table.operations.map ActionRuntime.summary).length := by
      rw [List.length_map]
      omega
    rw [List.getElem?_append_left index, List.getElem?_map, found]
    rfl
  rw [reading.original.ready.members] at installed
  have bound := (lookupRoutine_before installed).2
  simp only [ApplicationPackageCalls.completedEnvironment, List.length_map, List.length_take] at bound
  have completed := Nat.le_trans bound (Nat.min_le_left _ _)
  have entry := ApplicationPackageCalls.completedEnvironment_lookup _ id positive completed
    (Nat.le_of_eq (PackageBindings.completeMetadata_count reading.program.complete))
  have same := Option.some.inj (installed.symm.trans entry)
  exact ⟨completed, congrArg RoutineEffects.signature same, congrArg RoutineEffects.effects same⟩

/-- The scalar body used by Main's getter expression and the procedure
library's action adapter agree on every reached store and argument vector. -/
theorem scalar_getter (table : reading.ActionTable) {k : Nat} {body : Body} {sig : Signature}
    (found : table.operations[k]? = some body) (getter : body.signature = .function sig) :
    ∃ f : ExpressionFunctions.PackageFunction,
      reading.original.main.final.functions.routines[k]? = some (some f) ∧ f.signature = sig ∧
      ∀ frame, reading.program.body.info.stateSchema.Fits frame →
      ∀ args, ArgumentsFit f.signature.formals args →
        f.run frame args = some ((body.total reading.program.specification.info.stateSchema
          .static frame args).2.outputs.headD (.integer 0)) := by
  have atId : lookupRoutine table.operations (k + 1) = some body := by
    simpa only [lookupRoutine, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one] using found
  have summary := table.signature_effects atId
  have signature := summary.2.1.symm.trans getter
  have index : k < reading.original.main.final.functions.routines.length := by
    rw [reading.original.ready.length]
    exact summary.1
  have chosen := List.getElem?_eq_getElem index
  generalize reading.original.main.final.functions.routines[k] = slot at chosen
  have relation := reading.original.ready.slots k slot chosen
  cases slot with
  | none =>
    change (reading.program.body.info.routineAt (k + 1)).kind = .procedure at relation
    simp only [PackageBindings.Routine.signature, relation, reduceCtorEq] at signature
  | some f =>
    obtain ⟨_, _, slotSignature⟩ := relation
    obtain ⟨_, _, _, _, entry⟩ := table.entries k body found
    refine ⟨f, chosen, RoutineSignature.function.inj (slotSignature.symm.trans signature), ?_⟩
    intro frame fit args typed
    exact (reading.original.ready.agrees k f chosen frame fit args typed).trans
      (congrArg some (entry.installed.getter sig getter frame args))

/-- Each individual check group is the one collected in this public reading.
The grouping includes empty groups and follows original completion order. -/
theorem check_group (table : reading.ActionTable) {id group}
    (selected : lookupRoutine table.groups id = some group) :
    ∀ check ∈ group, check ∈ reading.checks ∧ check.InFragment := by
  have positive := (lookupRoutine_before selected).1
  simp only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte] at selected
  intro check member
  have inGroup : group ∈ table.groups := List.mem_iff_getElem?.mpr ⟨_, selected⟩
  have inActions : check ∈ reading.original.inventory.actions := by
    rw [← table.inventory]
    exact List.mem_flatten.mpr ⟨group, inGroup, member⟩
  have covered : check ∈ reading.checks :=
    List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ inActions)))
  exact ⟨covered, reading.fragment check covered⟩

/-- An action in a history is dispatched by the actual final Main library.
The getter interface uses its usual static world. The installed protected
interpreter does not inspect the world, so it returns this step's own value. -/
theorem dispatch (table : reading.ActionTable) {world before request observation}
    (step : ActionAt reading.program.specification.info.stateSchema world table.operations before request observation) :
    let library := reading.original.inventory.library
    ∃ body, lookupRoutine table.operations request.identity = some body ∧
      body.run world before request.arguments = some (observation.store, observation.returned) ∧
      (∀ sig, body.signature = .procedure sig →
        ∃ entry, library.procedureAt request.identity = some entry ∧ entry.signature = sig ∧
          entry.run world before request.arguments = some (observation.store, observation.returned)) ∧
      (∀ sig, body.signature = .function sig →
        library.environment.functions request.identity before request.arguments =
          observation.returned.outputs.headD (.integer 0) ∧ observation.store = before) := by
  obtain ⟨body, found, ran, dispatched, _, _, unchanged⟩ := step.performed
  obtain ⟨_, _, _, _, source⟩ := table.selected found
  refine ⟨body, found, ran, ?_, ?_⟩
  · intro sig kind
    have installed := source.installed.procedure
    rw [Body.procedureEntry, kind] at installed
    exact ⟨_, installed, rfl, dispatched⟩
  · intro sig kind
    refine ⟨(source.installed.getter sig kind before request.arguments).trans ?_, unchanged sig kind⟩
    have original := source.original
    obtain ⟨_, _, _, _, _, rfl⟩ := original.original
    have same := Body.dispatch_total dispatched
    exact congrArg (fun result : Frame × ScalarProcedures.Return =>
      result.2.outputs.headD (.integer 0)) same.symm

/-- All component-domain stores and typed request sequences are covered.
In particular no ordinary state, initial value or Main path is required. -/
theorem histories (table : reading.ActionTable) {world : World} (permitted : world.Fits)
    {before} (fits : reading.program.specification.info.stateSchema.Fits before)
    (requests : List Request) (typed : ∀ request ∈ requests, request.Fits table.operations) :
    ∃ observations final,
      History reading.program.specification.info.stateSchema world table.operations before requests observations final ∧
      reading.program.specification.info.stateSchema.Fits final :=
  finite_history reading.component_valid permitted table.checked fits requests typed

/-- On the whole package store the same history simultaneously describes
the actual component adapter and the complete extended state invariant. -/
theorem package_histories (table : reading.ActionTable) {world : World} (permitted : world.Fits)
    {before} (fits : reading.program.body.info.stateSchema.Fits before)
    (requests : List Request) (typed : ∀ request ∈ requests, request.Fits table.operations) :
    ∃ observations final,
      History reading.program.specification.info.stateSchema world table.operations before requests observations final ∧
      History reading.program.body.info.stateSchema world table.operations before requests observations final ∧
      reading.program.body.info.stateSchema.Fits final ∧
      ∀ observation ∈ observations,
        reading.program.body.info.stateSchema.Fits observation.store ∧ observation.returned.events = [] := by
  have privateFits : reading.program.specification.info.stateSchema.Fits before :=
    fun d member => fits d (reading.component_prefix.subset member)
  obtain ⟨_, _, actions, _⟩ := table.histories permitted privateFits requests typed
  obtain ⟨observations, final, full, valid⟩ :=
    finite_history reading.schema_valid permitted table.checked_full fits requests typed
  obtain ⟨rfl, rfl⟩ := actions.same_execution full
  exact ⟨_, _, actions, full, valid, full.actions_fit⟩

/-- The initialized history starts with the actual source-order component
and ordinary initializer folds of this very reading. -/
theorem initialized_histories (table : reading.ActionTable)
    (strings : Bindings.Values) (input : Silver.Source) (flag : Bool)
    {world : World} (permitted : world.Fits)
    (requests : List Request) (typed : ∀ request ∈ requests, request.Fits table.operations) :
    let values := reading.initialization strings input flag
    let before := loadOrderedStates strings input flag (reading.program.specification.info.protectedStateCount + 1)
      values.specificationValues.publicValues
      (Specification.loadOrderedComponents strings input flag 1 values.specificationValues.componentEntry
        ⟨Integer.emptyStore, Boolean.emptyStore⟩ values.specificationValues.components) values.states
    ∃ observations final,
      History reading.program.specification.info.stateSchema world table.operations before requests observations final ∧
      History reading.program.body.info.stateSchema world table.operations before requests observations final ∧
      reading.program.body.info.stateSchema.Fits final := by
  dsimp only
  rw [(reading.initialization strings input flag).initial_state]
  obtain ⟨observations, final, actions, full, valid, _⟩ :=
    table.package_histories permitted (initialState_fits reading.schema_valid) requests typed
  exact ⟨observations, final, actions, full, valid⟩

end ActionTable

/-- The lock predicate names exactly the source-selected operations.
Neither an ordinary suffix slot nor a missing ordinal can be acquired. -/
theorem ActionTable.locked_iff {reading : Reading ctx sources} (table : reading.ActionTable) (id : Nat) :
    Locking.holds reading.metadata (.routine id) = true ↔
      ∃ body, lookupRoutine table.operations id = some body := by
  simp only [Locking.holds, decide_eq_true_eq, ← table.boundary]
  constructor
  · rintro ⟨positive, active⟩
    have index : id - 1 < table.operations.length := by omega
    exact ⟨table.operations[id - 1], by
      simp only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte, List.getElem?_eq_getElem index]⟩
  · rintro ⟨_, found⟩
    exact lookupRoutine_before found

/-- The post-Main metadata includes the declaration and body direct-callee
union. Every path in that graph has at most one held application lock. -/
theorem path_ceiling (reading : Reading ctx sources) {caller stack}
    (path : Locking.Path reading.metadata caller stack) :
    Locking.lockDepth reading.metadata caller stack ≤ 1 :=
  Locking.path_ceiling reading.metadata_complete path

theorem priority_at_acquisition (reading : Reading ctx sources) {base ceiling caller priority id}
    (bound : base ≤ ceiling) (active : Locking.ActivePriority base ceiling reading.metadata caller priority)
    (entered : Locking.Direct reading.metadata caller id)
    (object : Locking.holds reading.metadata (.routine id) = true) :
    priority ≤ ceiling ∧ Locking.ActivePriority base ceiling reading.metadata (.routine id) ceiling ∧
      ∀ next, ¬Locking.Direct reading.metadata (.routine id) next :=
  Locking.priority_at_acquisition reading.metadata_complete bound active entered object

/-- Static acquisition safety on the pinned Linux priority range. Producer
report ownership and runtime scheduling remain separate evidence. -/
theorem linux_priority_at_acquisition (reading : Reading ctx sources) {caller priority id}
    (active : Locking.ActivePriority 48 97 reading.metadata caller priority)
    (entered : Locking.Direct reading.metadata caller id)
    (object : Locking.holds reading.metadata (.routine id) = true) :
    priority ≤ 97 ∧ Locking.ActivePriority 48 97 reading.metadata (.routine id) 97 ∧
      ∀ next, ¬Locking.Direct reading.metadata (.routine id) next :=
  reading.priority_at_acquisition Locking.linux_priority active entered object

/-- A single public reading supplies all installed operations, source checks,
finite histories and final lock graph. The table is constructed from its own
inventory, with no caller-supplied action or completed library. -/
structure Safety (reading : Reading ctx sources) where
  table : reading.ActionTable
  locked : ∀ id, Locking.holds reading.metadata (.routine id) = true ↔
    ∃ body, lookupRoutine table.operations id = some body
  histories : ∀ (world : World), world.Fits → ∀ before, reading.program.specification.info.stateSchema.Fits before →
    ∀ requests : List Request, (∀ request ∈ requests, request.Fits table.operations) →
      ∃ observations final,
        History reading.program.specification.info.stateSchema world table.operations before requests observations final ∧
        reading.program.specification.info.stateSchema.Fits final
  paths : ∀ caller stack, Locking.Path reading.metadata caller stack → Locking.lockDepth reading.metadata caller stack ≤ 1
  acquisitions : ∀ caller priority id, Locking.ActivePriority 48 97 reading.metadata caller priority →
    Locking.Direct reading.metadata caller id → Locking.holds reading.metadata (.routine id) = true →
      priority ≤ 97 ∧ Locking.ActivePriority 48 97 reading.metadata (.routine id) 97 ∧
        ∀ next, ¬Locking.Direct reading.metadata (.routine id) next
  discharged : Semantics.discharge (reading.checks.map Predicate.Check.toObligation) = true

theorem protected_safety (reading : Reading ctx sources) : Nonempty reading.Safety := by
  obtain ⟨table⟩ := reading.action_table
  exact ⟨⟨table, table.locked_iff, fun _ permitted _ fits => table.histories permitted fits,
    fun _ _ => reading.path_ceiling, fun _ _ _ => reading.linux_priority_at_acquisition, reading.discharge.1⟩⟩

end Reading

theorem Context.protected_safety (admitted : ctx.Admitted sources) :
    Nonempty (Reading ctx sources) ∧ ∀ reading : Reading ctx sources, Nonempty reading.Safety :=
  ⟨ctx.reading admitted, Reading.protected_safety⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
