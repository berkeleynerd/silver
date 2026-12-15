module

public import Silver.ProtectedToolDomain
public import Silver.ScalarInitializerPackedExecutionBounds

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Packages Packages.ProtectedObjects Locking
open Occurrence Occurrence.Mixed ExpressionFunctions ExpressionFunctions.PackageNative
open ProtectedObjects.Initialization
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

/-- The semantic obligation proved at each protected declaration. There is
no reachability test, initial-store restriction or hypothesis about calls
returning successfully. Output types contain the complete procedure tuple
or the singleton function result. -/
def Transfer (schema : StateSchema) (body : Occurrence.Mixed.PackageBody.Body) : Prop :=
  ∀ world : World, world.Fits → ∀ frame, schema.Fits frame → ∀ args,
    ArgumentsFit body.signature.inputTypes args →
      ∃ store result, body.run world frame args = some (store, result) ∧
        body.dispatch schema world frame args = some (store, result) ∧
        schema.Fits store ∧ result.Fits body.signature.outputTypes body.summary world ∧
        ChangesOnly body.effects.writes frame store ∧ result.events = [] ∧
        (∀ sig, body.signature = .function sig → store = frame)

theorem transfer {schema body} (valid : StateSchema.Valid schema) (safe : CheckedAction schema body) :
    Transfer schema body := by
  intro world permitted frame fits args inputs
  obtain ⟨store, result, dispatched, ran, preserved, outputs⟩ :=
    body.dispatch_reached valid safe.covered safe.sound safe.writes safe.locality permitted fits inputs
  have writes := safe.writes _ _ _ _ _ ran
  exact ⟨store, result, ran, dispatched, preserved, outputs, writes, safe.quiet _ _ _ _ _ ran,
    fun sig kind => changesOnly_empty (safe.readOnly sig kind ▸ writes)⟩

/-- Preserve the very installation on which actionCode checks all statements
and expressions, including untaken arms. Keep its check group even if empty. -/
def OriginalAction (reading : Reading ctx sources) (row : BodyFrame.OperationRow)
    (body : Occurrence.Mixed.PackageBody.Body) (group : List Predicate.Check) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let declarations := ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let spec := reading.program.specification
  let seeds := reading.original.inventory.specified.seeds
  ∃ (i : ActionRuntime.Installation) (env : Statements.Environment),
    i.Original file calls declarations row (sources.prefix .packageSpecification) spec seeds env ∧
    actionCode i.code = true ∧
    i.checks file calls row (sources.prefix .packageSpecification) spec seeds env = some group ∧
    body = i.body file calls (ExpressionFunctions.packageHeader file.prefixBytes row.before row.info)
      seeds env row.result

def ActionSafe (reading : Reading ctx sources) (owner : PackageBindings.NameSpan) (id : Nat) : Prop :=
  owner = reading.program.specification.info.protectedObject ∧
  (∀ next, ¬Direct reading.metadata (.routine id) next) ∧
  ∀ table : reading.ActionTable, ∃ body row group,
    lookupRoutine table.operations id = some body ∧
    lookupRoutine table.rows id = some row ∧
    lookupRoutine table.groups id = some group ∧
    reading.ActionEntry id row body group ∧
    OriginalAction reading row body group ∧
    (∀ check ∈ group, check ∈ reading.checks ∧ check.Valid ∧ check.discharge = true) ∧
    body.signature = (reading.program.body.info.routineAt id).signature reading.program.body.info ∧
    body.effects = (reading.program.body.info.routineAt id).effects reading.program.body.info ∧
    Transfer reading.program.specification.info.stateSchema body ∧
    Transfer reading.program.body.info.stateSchema body

theorem action_safe (reading : Reading ctx sources) {id}
    (locked : holds reading.metadata (.routine id) = true) :
    ActionSafe reading reading.metadata.protectedObject id := by
  obtain ⟨safety⟩ := reading.protected_safety
  refine ⟨safety.table.owner, fun _ => protected_cannot_call reading.metadata_complete locked, ?_⟩
  intro table
  obtain ⟨body, found⟩ := (table.locked_iff id).mp locked
  obtain ⟨row, group, original, collected, entry⟩ := table.selected found
  obtain ⟨_, signature, effects⟩ := table.signature_effects found
  refine ⟨body, row, group, found, original, collected, entry, entry.original.original, ?_,
    signature, effects, transfer reading.component_valid entry.checked,
    transfer reading.schema_valid (table.checked_full id body found)⟩
  intro check member
  obtain ⟨present, fragment⟩ := table.check_group collected check member
  exact ⟨present, Predicate.Check.fragment_valid fragment, Predicate.Check.fragment_discharge fragment⟩

/-- Both callable views are indexed by the single completed routine ordinal.
This includes unused ordinary wrappers, procedures and expression functions. -/
def RoutineSafe (reading : Reading ctx sources) (id : Nat) : Prop :=
  let info := reading.program.body.info
  let library := reading.original.inventory.library
  let routines := reading.original.main.final.functions.routines
  reading.metadata.routineAt id = info.routineAt id ∧
    lookupRoutine library.effects id = some ⟨(info.routineAt id).signature info, (info.routineAt id).effects info⟩ ∧
    ProcedureSlot info library id ∧
    (∀ entry, library.procedureAt id = some entry → entry.Valid info.stateSchema) ∧
    (∃ slot, routines[id - 1]? = some slot ∧ PackageSlot info (info.routineAt id) slot) ∧
    ∀ f, routines[id - 1]? = some (some f) →
      f.LocalOn info.stateSchema ∧ ∀ frame, info.stateSchema.Fits frame →
        (∀ allowed, (f.atFrame frame).Sound allowed) ∧
        ∀ args, ArgumentsFit f.signature.formals args →
          f.run frame args = some (library.environment.functions id frame args)

theorem routine_safe (reading : Reading ctx sources) {id} (positive : 0 < id)
    (active : id ≤ reading.metadata.routines.length) : RoutineSafe reading id := by
  let info := reading.program.body.info
  have same := reading.metadata_source.2.2.2.2.1
  have completed := PackageBindings.completeMetadata_count reading.program.complete
  have available : id ≤ info.completed := by rw [completed, ← same]; exact active
  have ready := reading.original.ready
  have index : id - 1 < reading.original.main.final.functions.routines.length := by
    rw [ready.length]
    change id - 1 < info.completed
    omega
  have succ : id - 1 + 1 = id := Nat.sub_add_cancel positive
  refine ⟨?_, ?_, ready.procedureSlots id positive available, ready.validProcedures id, ?_, ?_⟩
  · simp only [PackageBindings.Metadata.routineAt, same]
  · rw [ready.members]
    exact ApplicationPackageCalls.completedEnvironment_lookup _ id positive available (Nat.le_of_eq completed)
  · have chosen := List.getElem?_eq_getElem index
    exact ⟨_, chosen, by simpa only [succ] using ready.slots _ _ chosen⟩
  · intro f found
    have member := List.mem_iff_getElem?.mpr ⟨_, found⟩
    refine ⟨ready.valid.packageLocalOn f member, ?_⟩
    intro frame fit
    exact ⟨ready.valid.packageBodies f member frame fit, fun args typed => by
      simpa only [succ] using ready.agrees _ f found frame fit args typed⟩

/-- Semantic interpretation of a structural check on this particular
accepted source, never on an independently supplied operation list. -/
def Duty.Valid (reading : Reading ctx sources) : Duty → Prop
  | .elaborate =>
    ∀ strings input flag,
      let values := reading.initialization strings input flag
      reading.program.body.info.stateSchema.Fits
        (loadOrderedStates strings input flag (reading.program.specification.info.protectedStateCount + 1)
          values.specificationValues.publicValues
          (Specification.loadOrderedComponents strings input flag 1 values.specificationValues.componentEntry
            ⟨Integer.emptyStore, Boolean.emptyStore⟩ values.specificationValues.components) values.states)
  | .main =>
    reading.original.main.BodyBounds ∧ reading.original.main.declarations.ClosedCallees ∧
    reading.PackageCalleeBounds ∧ reading.PhysicalReads ∧
    (∀ args, reading.original.main.run args = some (reading.original.runtime args)) ∧
    (∀ caller stack, Path reading.metadata caller stack → lockDepth reading.metadata caller stack ≤ 1)
  | .routine id => RoutineSafe reading id
  | .action owner id => ActionSafe reading owner id
  | .call caller id =>
    0 < id ∧ id ≤ reading.metadata.completed ∧ holds reading.metadata caller = false ∧
      (∀ owner, caller = .routine owner → id < owner)
  | .acquire owner caller id =>
    owner = reading.program.specification.info.protectedObject ∧ holds reading.metadata caller = false ∧
    (48 : Nat) ≤ 97 ∧
    (∀ base ceiling priority, base ≤ ceiling → ActivePriority base ceiling reading.metadata caller priority →
      priority ≤ ceiling ∧ ActivePriority base ceiling reading.metadata (.routine id) ceiling ∧
        ∀ next, ¬Direct reading.metadata (.routine id) next)

theorem semantic (reading : Reading ctx sources) {d} (required : Required reading.metadata d) :
    d.Valid reading := by
  cases required with
  | elaborate =>
    intro strings input flag
    dsimp only
    rw [(reading.initialization strings input flag).initial_state]
    exact initialState_fits reading.schema_valid
  | main => exact ⟨reading.mainBounds, reading.original.main.declarations.closedCallees,
      reading.packageCalleeBounds, reading.physicalReads, reading.original.ran, fun _ _ => reading.path_ceiling⟩
  | routine positive active => exact routine_safe reading positive active
  | action locked => exact action_safe reading locked
  | call edge => exact direct_invariant reading.metadata_complete edge
  | acquire edge locked =>
    obtain ⟨safety⟩ := reading.protected_safety
    exact ⟨safety.table.owner, (direct_invariant reading.metadata_complete edge).2.2.1,
      linux_priority, fun _ _ _ bound active => reading.priority_at_acquisition bound active edge locked⟩

def inventory (sources : ApplicationUnits.Bundle) (info : PackageBindings.Metadata)
    (checks : List Predicate.Check) (extra : List Duty) : List Semantics.Obligation :=
  checks.map Predicate.Check.toObligation ++ extra.map (Duty.obligation sources info)

def Finished (obligations : List Semantics.Obligation) : Prop :=
  Semantics.discharge obligations = true ∧
  ∃ steps, steps ≤ obligations.length + 1 ∧ Semantics.DischargeSteps obligations true steps

theorem finished {obligations} (checked : Semantics.discharge obligations = true) : Finished obligations := by
  obtain ⟨n, bound, ran⟩ := Semantics.discharge_terminates obligations
  rw [checked] at ran
  exact ⟨checked, n, bound, ran⟩

theorem discharge (reading : Reading ctx sources) {checks extra}
    (scalar : Semantics.discharge (checks.map Predicate.Check.toObligation) = true)
    (required : ∀ d ∈ extra, Required reading.metadata d) :
    Finished (inventory sources reading.metadata checks extra) := by
  apply finished
  apply (Semantics.discharge_iff _).mpr
  intro check member
  rcases List.mem_append.mp member with basic | extended
  · exact (Semantics.discharge_iff _).mp scalar check basic
  · obtain ⟨d, present, rfl⟩ := List.mem_map.mp extended
    exact structural reading (required d present)

theorem complete (reading : Reading ctx sources) :
    Finished (inventory sources reading.metadata reading.checks (duties reading.metadata)) ∧
    (∀ check ∈ reading.checks, check.Valid) ∧
    ∀ d, Required reading.metadata d → d ∈ duties reading.metadata ∧ d.Valid reading :=
  ⟨discharge reading reading.discharge.1 (fun _ present => duties_exact.mp present),
    fun _ present => Predicate.Check.fragment_valid (reading.fragment _ present),
    fun _ required => ⟨duties_exact.mpr required, semantic reading required⟩⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
