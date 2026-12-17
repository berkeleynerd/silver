module

public import Silver.StaticTaskQueueSchedules
public import Silver.StaticTaskBoundContext
public import Silver.ProtectedCurrentActions
public import Silver.ProtectedLockGraph
public import Silver.PackageBindingsCompletionFacts

@[expose] public section
noncomputable section

/-! At the task suffixes, the original package readers have consumed exactly
the package headers and the singleton declaration and completion. The suffix
reader still owes the worker inventory, resolution of each call and null Main.
No acceptance of these bytes by the task-free package footer is required. -/
namespace Silver.Packages.ProtectedObjects.StaticTasks
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageObjectRows
open ApplicationPackageRoutineSources ApplicationPackageExportRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)
open MainPhysical.Application ActionSource ActionRuntime

/-- Both offsets handed to the task readers are retained in the original
results. These equations use the same packed units and component readers. -/
structure OriginalPrefix (ctx : CurrentTools.Context) (sources : Bundle) where
  valid : sources.Valid
  first : SpecificationState
  spec : SpecificationResult
  outer : UnitState
  completed : CompletionResult
  entered : specificationStart (modelSpecificationCalls ctx.booleans.condition)
    (sources.prefix .packageSpecification) {units := sources.units} = .loop first
  declared : Specification.read ctx.booleans.condition (sources.prefix .packageSpecification)
    first.exports first.info = spec
  present : spec.exports.position ≠ 0
  noExports : spec.info.exports = []
  bodyState : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true
  started : startUnit (BodyContext.calls (PackageReaders.unitCalls (.packed sources .packageBody) (bodyLength valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary))
    (sources.prefix .packageBody) spec.exports spec.info = .continued outer
  read : BodyFrame.readBody (Completion.step (MainPhysical.expression (.packed sources .packageBody))
    (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary))
    (sources.prefix .packageBody) outer.globals outer.info = completed
  closed : completed.globals.position ≠ 0
  complete : completeMetadata ⟨1, sources.pool.take sources.used⟩ completed.info = true

variable {ctx : CurrentTools.Context} {sources : Bundle}

/-- The task reader resolves the owner and operation against the same final
metadata. Its suffix traversal must also justify each worker's source spans. -/
structure Resolved (text : Text) (info : Metadata) (objectName operationName : NameSpan)
    (target : Nat) : Prop where
  positive : 1 ≤ target
  bound : target ≤ info.protectedRoutineCount
  kind : (info.routineAt target).kind = .procedure
  arity : (info.routineAt target).count = 0
  operation : sameName text operationName (info.routineAt target).specName = true
  owner : sameName text objectName info.protectedObject = true

namespace OriginalPrefix

abbrev calls (r : OriginalPrefix ctx sources) :=
  PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength r.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary

abbrev locals (r : OriginalPrefix ctx sources) :=
  Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) (bodyLength r.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary

abbrev step (r : OriginalPrefix ctx sources) :=
  Completion.step (MainPhysical.expression (.packed sources .packageBody)) r.calls

theorem body (r : OriginalPrefix ctx sources) :
    BodyFrame.BodyRead r.step (sources.prefix .packageBody) r.outer.globals r.outer.info r.completed :=
  BodyFrame.readBody_source r.read r.closed

theorem declaration (r : OriginalPrefix ctx sources) :
    Nonempty (Specification.DeclarationHistory ctx.booleans.condition (sources.prefix .packageSpecification)
      r.first.exports r.first.info r.spec) := by
  rw [← r.declared]
  exact Specification.declaration_history _ _ _ _ (by rw [r.declared]; exact r.present)

private theorem first_typed (r : OriginalPrefix ctx sources) :
    SpecificationMetadataTypes.StateTyped (sources.prefix .packageSpecification) r.first := by
  have start := SpecificationMetadataTypes.start ctx.booleans.condition
    (specification_prefix_valid sources r.valid .packageSpecification) {units := sources.units}
    (specification_seed_typed sources r.valid.1)
  rwa [r.entered] at start

private theorem start_fields {calls : SpecificationCalls} {text units first}
    (entered : specificationStart calls text {units} = .loop first) :
    first.info.units = units ∧ first.info.routines = [] ∧
    first.exports.scalarNames = [] ∧ first.exports.booleanNames = [] ∧
    ApplicationPackageRoutineClosedFrames.Tables first.exports := by
  dsimp only [specificationStart] at entered
  split at entered
  · cases entered
  · split at entered
    · cases entered
    · cases entered
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem first_fields (r : OriginalPrefix ctx sources) :
    r.first.info.units = sources.units ∧ r.first.info.routines = [] ∧
    r.first.exports.scalarNames = [] ∧ r.first.exports.booleanNames = [] ∧
    ApplicationPackageRoutineClosedFrames.Tables r.first.exports :=
  start_fields r.entered

private theorem header_fields {calls : UnitCalls} {text exports info outer}
    (started : startUnit calls text exports info = .continued outer) :
    outer.info.states = info.states ∧ outer.info.protectedObject = info.protectedObject ∧
    outer.info.protectedRoutineCount = info.protectedRoutineCount := by
  dsimp only [startUnit] at started
  split at started
  · contradiction
  · split at started
    · contradiction
    · cases started
      exact ⟨rfl, rfl, rfl⟩

theorem states (r : OriginalPrefix ctx sources) : r.completed.info.states = r.spec.info.states :=
  r.body.states.trans (header_fields r.started).1

theorem owner (r : OriginalPrefix ctx sources) :
    r.completed.info.protectedObject = r.spec.info.protectedObject :=
  r.body.owner.trans (header_fields r.started).2.1

theorem declarations (r : OriginalPrefix ctx sources) : DeclarationTables r.spec.info r.completed.info :=
  (start_declarations r.started).trans (body_declarations r.body)

private theorem outer_domain (r : OriginalPrefix ctx sources) :
    UnitDomain (sources.prefix .packageBody) r.outer := by
  have spec := Specification.read_typed ctx.booleans.condition
    (specification_prefix_valid sources r.valid .packageSpecification)
    r.first.exports r.first_typed.2 r.first.info r.first_typed.1
  rw [r.declared] at spec
  exact BodyContext.domain ctx.booleans.condition
    (PackageReaders.completion (.packed sources .packageBody) (bodyLength r.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
    (specification_prefix_valid sources r.valid .packageBody) r.spec.exports
    ⟨spec.2.typed, r.bodyState⟩ r.spec.info spec.1 r.started

theorem typed (r : OriginalPrefix ctx sources) : r.completed.info.Typed := by
  have size := specification_prefix_valid sources r.valid .packageBody
  have domain := PackageReaders.completion_domain (.packed sources .packageBody) (bodyLength r.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary size
  exact (r.body.domain domain size r.outer_domain.frame r.outer_domain.metadata).2

theorem schema (r : OriginalPrefix ctx sources) : r.spec.info.stateSchema.Valid := by
  have ready := r.completed.info.stateSchema_valid r.typed (completeMetadata_valid r.complete)
  rwa [state_schema_equal r.states] at ready

private theorem positions (r : OriginalPrefix ctx sources) :
    (sources.prefix .packageSpecification).length < r.outer.globals.position ∧
    (sources.units .packageBody).first < r.outer.globals.position ∧
    r.outer.globals.position ≤ (sources.prefix .packageBody).length + 1 := by
  have units : r.spec.info.units = sources.units := by
    rw [← r.declared]
    exact (Specification.read_post ..).1.trans r.first_fields.1
  have cursor := BodyContext.positions (reader := ctx.booleans.condition)
    (completion := PackageReaders.completion (.packed sources .packageBody) (bodyLength r.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary) r.started
  rw [units] at cursor
  refine ⟨?_, cursor⟩
  rw [sources.prefix_length r.valid .packageSpecification]
  have joined := r.valid.2.2.2.1
  have span := sources.span_bounds r.valid .packageSpecification
  omega

private theorem entry_sources (r : OriginalPrefix ctx sources) {saved inner}
    (entry : BodyFrame.Entry (sources.prefix .packageBody) r.outer.globals r.outer.info saved inner) :
    EntrySources (sources.prefix .packageBody) r.spec.exports.scalarNames r.outer.globals r.outer.info := by
  obtain ⟨history⟩ := r.declaration
  have positions := history.positions r.present
  have fields : r.spec.exports.scalarNames = r.first.exports.scalarNames ∧
      r.spec.exports.booleanNames = r.first.exports.booleanNames ∧
      ApplicationPackageRoutineClosedFrames.Tables r.spec.exports := by
    rw [← r.declared, Specification.read_exports _ _ _ _ (by rw [r.declared]; exact r.present)]
    have tables := r.first_fields.2.2.2.2
    exact ⟨rfl, rfl, tables.dynamicFirst, tables.names, tables.arrayNames⟩
  obtain ⟨integers, booleans⟩ := Initialization.startUnit_value_tables r.started
  have scalarRows := integers.trans fields.1
  have flagBindings := booleans.trans fields.2.1
  have order := start_rows (modelSpecificationCalls ctx.booleans.condition)
    (sources.prefix .packageSpecification) {units := sources.units}
  rw [r.entered] at order
  have earlier := history.private_position
  have boundary := r.positions
  have header := entry_header_progress entry boundary.2.2
  have states := (header_fields r.started).1
  refine ⟨reframe order.order scalarRows flagBindings (by omega),
    ApplicationPackageRoutineClosedFrames.unitStart_tables fields.2.2 r.started, ?_, ?_, ?_, ?_⟩
  · rw [integers]
    exact fun _ member => member
  · rw [states]
    exact positions.ordered
  · constructor
    · simp [integerRows, scalarRows, r.first_fields.2.2.1]
    · simp [flagRows, flagBindings, r.first_fields.2.2.2.1]
  · intro cell member
    have span := positions.bounds cell (states ▸ member)
    exact Nat.lt_trans (Nat.lt_of_lt_of_le span.2.1 span.2.2) (Nat.lt_trans boundary.1 header.1)

private theorem routine_sources (r : OriginalPrefix ctx sources) {saved inner}
    (entry : BodyFrame.Entry (sources.prefix .packageBody) r.outer.globals r.outer.info saved inner) :
    (sources.units .packageBody).first ≤ inner.position ∧
    RoutineSources (sources.prefix .packageSpecification) r.spec.exports.scalarNames
      (sources.prefix .packageBody) inner saved := by
  obtain ⟨history⟩ := r.declaration
  have bounds := r.positions
  have header := entry_header_progress entry bounds.2.2
  have cursor := entry_cursor entry
  have entered := entry.domain (specification_prefix_valid sources r.valid .packageBody)
    r.outer_domain.frame r.outer_domain.metadata
  have privateTables : DeclarationTables r.spec.info saved :=
    (start_declarations r.started).trans (by rw [entry.name]; exact ⟨rfl, rfl, rfl⟩)
  have states := (header_fields r.started).1
  have savedStates : saved.states = r.spec.info.states := (show saved.states = r.outer.info.states
    from entry.name ▸ rfl).trans states
  have declarations : StateDeclarations (sources.prefix .packageSpecification) r.outer.info.states := by
    rw [states]
    exact history.component_declarations r.present
  have modes : DeclaredFormalModes r.spec.info := by
    rw [← r.declared]
    exact Specification.protected_modes _ _ _ _ (by
      intro routine member
      rw [r.first_fields.2.1] at member
      cases member)
  have interfaces := InterfaceDomains.of_metadata r.typed (completeMetadata_valid r.complete)
  have tables := r.declarations
  refine ⟨by rw [cursor]; exact Nat.le_trans (Nat.le_of_lt bounds.2.1) (Nat.le_of_lt header.1),
    entry_source entry (r.entry_sources entry), entered.1, entered.2, ?_,
    OrdinaryState.StateNames.of_declarations
      (entry_declarations entry declarations (PackageNoCalls.specification_body_prefix r.valid)),
    state_bounds_from_final (savedStates.trans r.states.symm) r.complete,
    modes.of_declarations privateTables.parameters privateTables.routines,
    interfaces.of_declarations (privateTables.parameters.trans tables.parameters.symm)
      (privateTables.routines.trans tables.routines.symm), ?_⟩
  · rw [cursor]
    exact Nat.lt_trans bounds.1 header.1
  · rw [privateTables.exports, r.noExports]
    simp

/-- The declaration inventory and its evaluated literal initializers are
retained together, in source order. No package state follows the singleton. -/
structure Elaboration (r : OriginalPrefix ctx sources) (strings : Bindings.Values)
    (input : Source) (flag : Bool) where
  history : Specification.DeclarationHistory ctx.booleans.condition (sources.prefix .packageSpecification)
    r.first.exports r.first.info r.spec
  values : ApplicationPackageInitializers.OrderedValues
  rows : List (Specification.ComponentInitializerRow ctx.booleans.condition (sources.prefix .packageSpecification))
  readings : List (Specification.OriginalComponentInitializer ctx.booleans.condition (sources.prefix .packageSpecification))
  members : Specification.MemberInitialValues ctx.booleans.condition (sources.prefix .packageSpecification)
    history.entry .empty history.privatePart values
  inventory : Specification.ComponentInitializerInventory ctx.booleans.condition (sources.prefix .packageSpecification)
    history.privatePart rows r.spec
  ordered : readings.map Specification.OriginalComponentInitializer.row = rows
  objects : rows.map Specification.ComponentInitializerRow.object = history.objects
  fitting : Specification.OriginalComponentsFit strings input flag values readings
  loaded : Specification.loadOrderedComponents strings input flag 1 values
    ⟨Integer.emptyStore, Boolean.emptyStore⟩ readings = Packages.initialState r.spec.info.stateSchema

theorem elaborate (r : OriginalPrefix ctx sources) (strings : Bindings.Values) (input : Source) (flag : Bool) :
    Nonempty (r.Elaboration strings input flag) := by
  obtain ⟨history⟩ := r.declaration
  have first := Initialization.specification_start_values _ _ _ r.entered
  obtain ⟨values, rows, readings, members, inventory, ordered, objects, fits, loaded⟩ :=
    history.initial_values ctx.booleans.checkedReaders ctx.checked
      (specification_prefix_valid sources r.valid .packageSpecification)
      r.first_typed.2 r.first_typed.1 r.present .empty first.1 first.2 strings input flag
  exact ⟨⟨history, values, rows, readings, members, inventory, ordered, objects, fits, loaded _⟩⟩

/-- Each operation has its own physical source row, obligations and installed
library adapter. The execution table follows the complete source order. -/
structure Table (r : OriginalPrefix ctx sources) where
  rows : List BodyFrame.OperationRow
  operations : List Mixed.PackageBody.Body
  groups : List (List Predicate.Check)
  library : RoutineLibrary
  functions : ExpressionFunctions.Prefix
  source : ∃ saved inner ended,
    BodyFrame.Entry (sources.prefix .packageBody) r.outer.globals r.outer.info saved inner ∧
    BodyFrame.Completions r.step (sources.prefix .packageBody) inner saved rows ended ∧
    ended.globals.position ≠ 0 ∧ r.completed.info =
      {ended.info with protectedBodyEnd := BodyFrame.footerName (sources.prefix .packageBody) ended.globals.position}
  inventory : ActionRuntime.Inventory (.packed sources .packageBody) r.calls r.locals
    (sources.prefix .packageSpecification) r.spec [] {} .empty rows functions library groups.flatten
  ready : PrefixFacts r.completed.info functions library
  count : operations.length = r.completed.info.protectedRoutineCount
  complete : operations.length = rows.length
  grouped : groups.length = rows.length
  summaries : library.effects = operations.map ActionRuntime.summary
  entries : ∀ k body, operations[k]? = some body →
    CheckedAction r.spec.info.stateSchema body ∧
    Slot library r.spec.info.stateSchema (k + 1) body ∧
    ∃ row group, rows[k]? = some row ∧ groups[k]? = some group ∧
      row.result.info.completed = k + 1 ∧
      r.completed.info.routineAt (k + 1) = row.result.info.routineAt (k + 1) ∧
      FromRow (.packed sources .packageBody) r.calls r.locals (sources.prefix .packageSpecification)
        r.spec [] row body group

theorem table (r : OriginalPrefix ctx sources) : Nonempty r.Table := by
  obtain ⟨saved, inner, rows, ended, entry, history, live, _, count, _, footer, _⟩ := r.body.source
  have specValid := specification_prefix_valid sources r.valid .packageSpecification
  have size := specification_prefix_valid sources r.valid .packageBody
  have domain := PackageReaders.completion_domain (.packed sources .packageBody) (bodyLength r.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary size
  obtain ⟨first, source⟩ := r.routine_sources entry
  have originals := (completion_routine_sources history domain source live).2
  have starts := completion_starts history first
  have zero : saved.completed = 0 := entry.name ▸ entry.empty
  have states : saved.states = r.spec.info.states :=
    (show saved.states = r.outer.info.states from entry.name ▸ rfl).trans (header_fields r.started).1
  have schema : saved.stateSchema.Valid := by rw [state_schema_equal states]; exact r.schema
  obtain ⟨functions, library, installed, facts, _⟩ := completion_library
    (.direct r.first r.entered r.declared) r.present specValid (specification_seed_typed sources r.valid.1)
    (file := .packed sources .packageBody) r.valid size history live originals starts schema
    (PrefixFacts.initial saved zero) rfl
  obtain ⟨checks, inventory⟩ := installed.inventory
  have same (row : BodyFrame.OperationRow) (member : row ∈ rows) :
      row.info.stateSchema = r.spec.info.stateSchema := by
    obtain ⟨k, found⟩ := List.mem_iff_getElem?.mp member
    exact state_schema_equal ((history.rowAt live k row found).1.trans states)
  have accepted := history.accepted live (by rw [zero]; exact Nat.zero_le _)
  have closed (row : BodyFrame.OperationRow) (member : row ∈ rows) (i : Installation) env
      (source : i.Original (.packed sources .packageBody) r.calls r.locals row
        (sources.prefix .packageSpecification) r.spec [] env) : actionCode i.code = true := by
    have original := originals row member
    obtain ⟨inside, selected, progress, _⟩ := accepted.2.2 row member
    have header := operation_header_source (Completion.operation_of_row inside selected progress) original.frame
    exact source.nonblocking size original header (starts row member)
  obtain ⟨_, ops, groups, complete, grouped, collected, summaries, slots⟩ := inventory.associate same closed
  have ready : PrefixFacts r.completed.info functions library := by
    rw [footer]
    exact facts.protected_footer _
  refine ⟨⟨rows, ops, groups, library, functions, ⟨saved, inner, ended, entry, history, live, footer⟩,
    ?_, ready, complete.trans (count.trans r.body.scopes.2.symm), complete, grouped, summaries, ?_⟩⟩
  · rw [collected]
    exact inventory
  intro k body found
  obtain ⟨checked, slot, row, group, read, recorded, original⟩ := slots k body found
  obtain ⟨_, _, ordinal, after⟩ := history.rowAt live k row read
  rw [zero, Nat.zero_add] at ordinal
  change Slot _ _ (0 + k + 1) body at slot
  rw [Nat.zero_add] at slot
  refine ⟨checked, slot, row, group, read, recorded, ordinal, ?_, original⟩
  rw [footer]
  exact after.rows _ (Nat.succ_pos k) (Nat.le_of_eq ordinal.symm)

variable {r : OriginalPrefix ctx sources}

theorem Table.signature_effects (table : r.Table) {id body}
    (found : lookupRoutine table.operations id = some body) :
    body.signature = (r.completed.info.routineAt id).signature r.completed.info ∧
    body.effects = (r.completed.info.routineAt id).effects r.completed.info := by
  obtain ⟨positive, active⟩ := lookupRoutine_before found
  have installed : lookupRoutine table.library.effects id = some (ActionRuntime.summary body) := by
    rw [table.summaries]
    simp only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte] at found ⊢
    rw [List.getElem?_map, found]
    rfl
  rw [table.ready.members] at installed
  rw [table.count, ← r.body.prefix_shape.2.1] at active
  have selected := ApplicationPackageCalls.completedEnvironment_lookup _ id positive active r.body.prefix_shape.2.2
  have same := Option.some.inj (installed.symm.trans selected)
  exact ⟨congrArg RoutineEffects.signature same, congrArg RoutineEffects.effects same⟩

theorem Table.checked (table : r.Table) (id body)
    (found : lookupRoutine table.operations id = some body) : CheckedAction r.spec.info.stateSchema body := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (lookupRoutine_before found).1)
  simp only [lookupRoutine, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at found
  exact (table.entries k body found).1

theorem Table.procedure (table : r.Table) {objectName operationName target}
    (resolved : Resolved ⟨1, sources.prefix .packageBody⟩ r.completed.info objectName operationName target) :
    ∃ body, lookupRoutine table.operations target = some body ∧ body.signature = .procedure ⟨[]⟩ := by
  have positive := resolved.positive
  have bound := resolved.bound
  rw [← table.count] at bound
  have inside : target - 1 < table.operations.length := by omega
  have found : lookupRoutine table.operations target = some table.operations[target - 1] := by
    simp only [lookupRoutine, Nat.ne_of_gt positive, ↓reduceIte, List.getElem?_eq_getElem inside]
  refine ⟨_, found, ?_⟩
  rw [(table.signature_effects found).1, Routine.signature, resolved.kind]
  simp [Routine.formals, resolved.arity]

/-- The reader resolves a bare guard name against the original private
declarations. Target coverage supplies a producer and a consumer in either
order. With at most two workers the entry has a single possible caller. -/
def EntryChecked (r : OriginalPrefix ctx sources) {n : Nat} (target : Fin n → Nat)
    (barrier : Option Barrier) : Prop :=
  ∀ b, barrier = some b → b.target = 2 ∧ 1 ≤ b.cell ∧
    b.cell ≤ r.completed.info.protectedStateCount ∧ b.cell ≤ r.completed.info.states.length ∧
    (r.completed.info.stateAt b.cell).kind = .boolean ∧ n ≤ 2 ∧
    (∃ i, target i = 1) ∧ ∃ i, target i = 2

def Table.program (table : r.Table) {n : Nat} (target : Fin n → Nat) (barrier : Option Barrier) :
    Program n :=
  ⟨r.spec.info.stateSchema, table.operations, target, barrier⟩

/-- Lookup commutes with retaining the declaration fields. Body spans,
effect masks and completion status may change during installation. -/
theorem declared_routine (r : OriginalPrefix ctx sources) (index : Nat) :
    routineDeclaration (r.completed.info.routineAt index) = routineDeclaration (r.spec.info.routineAt index) := by
  have project (rows : List Routine) : routineDeclaration (rows.getD (index - 1) {}) =
      (rows.map routineDeclaration).getD (index - 1) (routineDeclaration {}) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases rows[index - 1]? <;> rfl
  simp only [Metadata.routineAt, project, r.declarations.routines]

theorem original_resolution (r : OriginalPrefix ctx sources) {objectName operationName target}
    (resolved : Resolved ⟨1, sources.prefix .packageBody⟩ r.completed.info objectName operationName target) :
    Resolved ⟨1, sources.prefix .packageBody⟩ r.spec.info objectName operationName target := by
  have same := r.declared_routine target
  have name := congrArg Routine.specName same
  change (r.completed.info.routineAt target).specName = (r.spec.info.routineAt target).specName at name
  have count := r.body.scopes.2.trans (header_fields r.started).2.2
  exact ⟨resolved.positive, count ▸ resolved.bound,
    (congrArg Routine.kind same).symm.trans resolved.kind,
    (congrArg Routine.count same).symm.trans resolved.arity,
    name ▸ resolved.operation, r.owner ▸ resolved.owner⟩

/-- Match a worker's protected call to the procedure actually installed by
the source completion loop. It runs on this acquisition's incoming frame. -/
theorem Table.dispatch (table : r.Table) {objectName operationName target world before observation}
    (resolved : Resolved ⟨1, sources.prefix .packageBody⟩ r.completed.info objectName operationName target)
    (action : ActionAt r.spec.info.stateSchema world table.operations before ⟨target, []⟩ observation) :
    ∃ entry, table.library.procedureAt target = some entry ∧ entry.signature = ⟨[]⟩ ∧
      entry.effects = (r.completed.info.routineAt target).effects r.completed.info ∧
      entry.run world before [] = some (observation.store, observation.returned) ∧
      ChangesOnly entry.effects.writes before observation.store := by
  obtain ⟨body, found, signature⟩ := table.procedure resolved
  obtain ⟨_, selected, _, dispatched, _, writes, _⟩ := action.performed
  cases Option.some.inj (selected.symm.trans found)
  have effects := (table.signature_effects found).2
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt resolved.positive)
  simp only [lookupRoutine, Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one] at found
  have installed := (table.entries k body found).2.1.procedure
  rw [Mixed.PackageBody.Body.procedureEntry, signature] at installed
  exact ⟨_, installed, rfl, effects, dispatched, writes⟩

variable {strings : Bindings.Values} {input : Source} {flag : Bool}

/-- Components precede the complete, ordered list of operation groups.
Empty groups and operations unreferenced by any worker are retained. -/
def Elaboration.checks (e : r.Elaboration strings input flag) (table : r.Table) : List Predicate.Check :=
  (e.rows.flatMap Specification.ComponentInitializerRow.obligations).map Predicate.Check.path ++
    table.groups.flatten

theorem Elaboration.fragment (e : r.Elaboration strings input flag) (table : r.Table) :
    ∀ check ∈ e.checks table, check.InFragment := by
  intro check member
  rcases List.mem_append.mp member with component | operation
  · obtain ⟨obligation, present, rfl⟩ := List.mem_map.mp component
    obtain ⟨item, _, present⟩ := List.mem_flatMap.mp present
    exact List.all_eq_true.mp item.checked obligation present
  · exact table.inventory.fragment check operation

def Discharged (checks : List Predicate.Check) : Prop :=
  Semantics.discharge (checks.map Predicate.Check.toObligation) = true ∧
    ∃ steps, steps ≤ checks.length + 1 ∧
      Semantics.DischargeSteps (checks.map Predicate.Check.toObligation) true steps

theorem Elaboration.discharge (e : r.Elaboration strings input flag) (table : r.Table) :
    Discharged (e.checks table) := by
  have finished : Semantics.discharge ((e.checks table).map Predicate.Check.toObligation) = true := by
    apply (Semantics.discharge_iff _).mpr
    intro obligation member
    obtain ⟨check, found, rfl⟩ := List.mem_map.mp member
    exact Predicate.Check.fragment_discharge (e.fragment table check found)
  obtain ⟨steps, bound, ran⟩ := Semantics.discharge_terminates ((e.checks table).map Predicate.Check.toObligation)
  rw [finished] at ran
  exact ⟨finished, steps, by simpa only [List.length_map] using bound, ran⟩

open ScalarProcedures (World)
variable {n : Nat}

private theorem entry_cell {target : Fin n → Nat} {barrier : Option Barrier}
    (guard : r.EntryChecked target barrier) {b} (present : barrier = some b) :
    ⟨.boolean b.cell, .boolean, .boolean (r.completed.info.stateAt b.cell).booleanInitial⟩ ∈
      r.spec.info.stateSchema := by
  obtain ⟨_, positive, _, bounded, kind, _⟩ := guard b present
  rw [← state_schema_equal r.states]
  refine List.mem_map.mpr ⟨b.cell - 1, List.mem_range.mpr (by omega), ?_⟩
  rw [Nat.sub_add_cancel positive]
  simp only [PackageBindings.StateDeclaration.semantic, kind]

private theorem entry_callers {target : Fin n → Nat} {barrier : Option Barrier}
    (guard : r.EntryChecked target barrier) {b} (present : barrier = some b) :
    (∃ i, target i ≠ b.target) ∧
      ∀ i j, target i = b.target → target j = b.target → i = j := by
  obtain ⟨ordinal, _, _, _, _, bound, ⟨producer, ordinary⟩, _⟩ := guard b present
  refine ⟨⟨producer, by rw [ordinary, ordinal]; decide⟩, ?_⟩
  intro i j first second
  have distinct : ∀ k, target k = b.target → k ≠ producer := by
    rintro k requested rfl
    simp [ordinary, ordinal] at requested
  have one := distinct i first
  have two := distinct j second
  omega

theorem Table.checked_program (table : r.Table) {n : Nat} {target : Fin n → Nat}
    {barrier : Option Barrier} (nonempty : 0 < n) (guard : r.EntryChecked target barrier)
    (sites : ∀ i, ∃ body, lookupRoutine table.operations (target i) = some body ∧
      body.signature = .procedure ⟨[]⟩) :
    (table.program target barrier).Checked := by
  refine ⟨nonempty, r.schema, table.checked, sites, ?_, ?_, ?_⟩
  · exact fun _ present => ⟨_, entry_cell guard present⟩
  · rintro i j ⟨a, first, one⟩ ⟨b, second, two⟩
    cases Option.some.inj (first.symm.trans second)
    exact (entry_callers guard first).2 i j one two
  · cases present : barrier with
    | none => exact ⟨⟨0, nonempty⟩, by simp [Program.Entry, Table.program]⟩
    | some b =>
      obtain ⟨i, ordinary⟩ := (entry_callers guard present).1
      exact ⟨i, by simpa [Program.Entry, Table.program] using ordinary⟩

/-- The source-selected table is ready before any worker starts. The
worker schedule is universally quantified, and so are the raw executions
for that schedule. A blocked choice does not imply system-wide deadlock. -/
structure Safety (r : OriginalPrefix ctx sources) (objectName operationName : Fin n → NameSpan)
    (target : Fin n → Nat) (barrier : Option Barrier) where
  table : r.Table
  guard : r.EntryChecked target barrier
  checked : (table.program target barrier).Checked
  resolved : ∀ i, Resolved ⟨1, sources.prefix .packageBody⟩ r.completed.info
    (objectName i) (operationName i) (target i)
  original : ∀ i, Resolved ⟨1, sources.prefix .packageBody⟩ r.spec.info
    (objectName i) (operationName i) (target i)
  locked : ∀ i, Locking.holds r.completed.info (.routine (target i)) = true ∧
    ∀ next, ¬Locking.Direct r.completed.info (.routine (target i)) next
  initialized : ∀ strings input flag, ∃ e : r.Elaboration strings input flag,
    Specification.loadOrderedComponents strings input flag 1 e.values
      ⟨Integer.emptyStore, Boolean.emptyStore⟩ e.readings = (table.program target barrier).initial.store ∧
      Discharged (e.checks table)
  schedules : ∀ (world : World), world.Fits → ∀ schedule,
    ∃ visits final, StaticTasks.Prefix (table.program target barrier) world
      (table.program target barrier).initial schedule visits final
  prefixes : ∀ (world : World), world.Fits → ∀ schedule visits final,
    StaticTasks.Prefix (table.program target barrier) world (table.program target barrier).initial schedule visits final →
    Safe (table.program target barrier) final ∧
    History r.spec.info.stateSchema world table.operations (table.program target barrier).initial.store
      (visits.map fun v => (table.program target barrier).request v.worker) (visits.map Visit.result) final.store ∧
    (∀ visit ∈ visits, visit.result.returned.outputs = [] ∧ visit.result.returned.events = []) ∧
    ∃ i event next, Step (table.program target barrier) world final (.worker i) event next ∧ next ≠ final

theorem safety (r : OriginalPrefix ctx sources) {n : Nat}
    (nonempty : 0 < n) (objectName operationName : Fin n → NameSpan) (target : Fin n → Nat)
    (resolved : ∀ i, Resolved ⟨1, sources.prefix .packageBody⟩ r.completed.info
      (objectName i) (operationName i) (target i))
    (barrier : Option Barrier) (guard : r.EntryChecked target barrier) :
    Nonempty (r.Safety objectName operationName target barrier) := by
  obtain ⟨table⟩ := r.table
  have checked : (table.program target barrier).Checked :=
    table.checked_program nonempty guard (fun i => table.procedure (resolved i))
  refine ⟨⟨table, guard, checked, resolved, fun i => r.original_resolution (resolved i), ?_, ?_,
    fun _ permitted => checked.run permitted checked.initial, ?_⟩⟩
  · intro i
    have held : Locking.holds r.completed.info (.routine (target i)) = true :=
      decide_eq_true ⟨(resolved i).positive, (resolved i).bound⟩
    exact ⟨held, fun _ => Locking.protected_cannot_call r.complete held⟩
  · intro strings input flag
    obtain ⟨e⟩ := r.elaborate strings input flag
    exact ⟨e, e.loaded, e.discharge table⟩
  · intro world permitted schedule visits final run
    obtain ⟨safe, history, empty⟩ := run.safe checked permitted checked.initial
    refine ⟨safe, history, ?_, checked.progress permitted safe⟩
    intro visit member
    exact ⟨empty visit member, (history.actions_fit _ (List.mem_map.mpr ⟨visit, member, rfl⟩)).2⟩

variable {objectName operationName : Fin n → NameSpan} {target : Fin n → Nat}
  {barrier : Option Barrier} {world : World} {s t : StaticTasks.State n}

/-- The static Linux rule assigns a worker the ceiling while it holds
the lock and its base priority otherwise. The host scheduler is separate. -/
def workerPriority (s : StaticTasks.State n) (i : Fin n) : Nat :=
  if s.phase i = .holding ∨ s.phase i = .servicing then 97 else 48

theorem Safety.acquisition (proof : r.Safety objectName operationName target barrier) {i : Fin n}
    (step : Step (proof.table.program target barrier) world s (.worker i) none t)
    (acquired : t.phase i = .holding) :
    s.phase i = .waiting ∧ s.Free ∧ t.store = s.store ∧
      workerPriority s i ≤ 97 ∧ workerPriority t i = 97 ∧
      Locking.holds r.completed.info (.routine (target i)) = true ∧
      ∀ next, ¬Locking.Direct r.completed.info (.routine (target i)) next := by
  cases step with
  | activate _ | submit _ | enqueue => simp [StaticTasks.State.update] at acquired
  | wait pending _ | blocked pending => simp [pending] at acquired
  | acquire pending free =>
    refine ⟨pending, free, rfl, ?_, by simp [workerPriority, acquired], proof.locked i⟩
    simp [workerPriority, pending]

/-- The guard reads the exact declaration-order Boolean restored by the
initializer fold. Its value is independent of the body's input and write
masks. Other operation slots need no barrier. -/
theorem Safety.initial_barrier (proof : r.Safety objectName operationName target barrier)
    {b : Barrier} (present : barrier = some b) {i : Fin n} (called : target i = b.target) :
    let p := proof.table.program target barrier
    p.Open i p.initial.store ↔ (r.completed.info.stateAt b.cell).booleanInitial = true := by
  have initial := initializeFrom_value r.schema (entry_cell proof.guard present)
    ⟨Integer.emptyStore, Boolean.emptyStore⟩
  have same : (initialState r.spec.info.stateSchema).booleans b.cell =
      (r.completed.info.stateAt b.cell).booleanInitial :=
    ScalarFunctions.Value.boolean.inj initial
  simp [Program.Open, Table.program, Program.initial, present, called, same]

/-- Every completed body is the installed action for the logical caller
on its actual incoming state. Service of an entry uses the producer's
poststore while that producer retains ownership. -/
theorem Safety.release (proof : r.Safety objectName operationName target barrier) {pick visit}
    (permitted : world.Fits) (before : Safe (proof.table.program target barrier) s)
    (step : Step (proof.table.program target barrier) world s pick (some visit) t) :
    s.Completed (proof.table.program target barrier) pick visit.worker t ∧
    t.store = visit.result.store ∧ visit.result.returned.outputs = [] ∧ visit.result.returned.events = [] ∧
    ∃ entry, proof.table.library.procedureAt (target visit.worker) = some entry ∧ entry.signature = ⟨[]⟩ ∧
      entry.effects = (r.completed.info.routineAt (target visit.worker)).effects r.completed.info ∧
      entry.run world s.store [] = some (t.store, visit.result.returned) ∧
      ChangesOnly entry.effects.writes s.store t.store := by
  obtain ⟨store, action, outputs⟩ := (step.safe proof.checked permitted before).2
  have installed := proof.table.dispatch (proof.resolved visit.worker) action
  exact ⟨step.completed, store, outputs, action.quiet, by rw [store]; exact installed⟩

end OriginalPrefix
end Silver.Packages.ProtectedObjects.StaticTasks
