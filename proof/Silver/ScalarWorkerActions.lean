module

public import Silver.ScalarWorkerPrefix
public import Silver.ScalarWorkerFunction

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Prefix
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageObjectRows
open ApplicationPackageRoutineSources ApplicationPackageExportRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)
open MainPhysical.Application ActionSource ActionRuntime

open StaticTasks ApplicationPackageNames

variable {ctx : CurrentTools.Context} {sources : Bundle}
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The declaration inventory and its evaluated literal initializers are
retained together, in source order. No package state follows the singleton. -/
structure Elaboration (r : Prefix ctx sources) (strings : Bindings.Values)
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

theorem elaborate (r : Prefix ctx sources) (strings : Bindings.Values) (input : Source) (flag : Bool) :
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
structure Table (r : Prefix ctx sources) where
  rows : List BodyFrame.OperationRow
  operations : List Mixed.PackageBody.Body
  groups : List (List Predicate.Check)
  library : RoutineLibrary
  functions : ExpressionFunctions.Prefix
  source : ∃ saved inner ended,
    BodyFrame.Entry (sources.prefix .packageBody) r.outer.globals r.outer.info saved inner ∧
    BodyFrame.Completions r.step (sources.prefix .packageBody) inner saved rows ended ∧
    ended.globals.position ≠ 0 ∧ r.protectedBody.info =
      {ended.info with protectedBodyEnd := BodyFrame.footerName (sources.prefix .packageBody) ended.globals.position}
  inventory : ActionRuntime.Inventory (.packed sources .packageBody) r.calls r.locals
    (sources.prefix .packageSpecification) r.spec [] {} .empty rows functions library groups.flatten
  ready : PrefixFacts r.protectedBody.info functions library
  noLocals : functions.locals = []
  count : operations.length = r.protectedBody.info.protectedRoutineCount
  complete : operations.length = rows.length
  grouped : groups.length = rows.length
  summaries : library.effects = operations.map ActionRuntime.summary
  entries : ∀ k body, operations[k]? = some body →
    CheckedAction r.spec.info.stateSchema body ∧
    Slot library r.spec.info.stateSchema (k + 1) body ∧
    ∃ row group, rows[k]? = some row ∧ groups[k]? = some group ∧
      row.result.info.completed = k + 1 ∧
      r.protectedBody.info.routineAt (k + 1) = row.result.info.routineAt (k + 1) ∧
      FromRow (.packed sources .packageBody) r.calls r.locals (sources.prefix .packageSpecification)
        r.spec [] row body group

theorem table (r : Prefix ctx sources) : Nonempty r.Table := by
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
    (show saved.states = r.outer.info.states from entry.name ▸ rfl).trans ((header_fields r.started).1.trans r.retained.1)
  have schema : saved.stateSchema.Valid := by rw [state_schema_equal states]; exact r.schema
  obtain ⟨functions, library, installed, facts, noLocals⟩ := completion_library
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
  have ready : PrefixFacts r.protectedBody.info functions library := by
    rw [footer]
    exact facts.protected_footer _
  refine ⟨⟨rows, ops, groups, library, functions, ⟨saved, inner, ended, entry, history, live, footer⟩,
    ?_, ready, noLocals, complete.trans (count.trans r.body.scopes.2.symm), complete, grouped, summaries, ?_⟩⟩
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

variable {r : Prefix ctx sources}

theorem Table.signature_effects (table : r.Table) {id body}
    (found : lookupRoutine table.operations id = some body) :
    body.signature = (r.protectedBody.info.routineAt id).signature r.protectedBody.info ∧
    body.effects = (r.protectedBody.info.routineAt id).effects r.protectedBody.info := by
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

theorem count (r : Prefix ctx sources) : r.protectedBody.info.protectedRoutineCount = 3 :=
  r.body.scopes.2.trans ((header_fields r.started).2.2.trans r.retained.2.2)

theorem completed_three (r : Prefix ctx sources) : r.protectedBody.info.completed = 3 :=
  r.body.prefix_shape.2.1.trans r.count

theorem outer_sources (r : Prefix ctx sources) :
    (sources.units .packageBody).first ≤ r.protectedBody.globals.position ∧
    RoutineSources (sources.prefix .packageSpecification) r.spec.exports.scalarNames
      (sources.prefix .packageBody) r.protectedBody.globals r.protectedBody.info := by
  obtain ⟨history⟩ := r.declaration
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, advance, reset⟩ := r.body.source
  have earlier : r.outer.globals.position < r.protectedBody.globals.position := by rw [reset]; exact advance
  have separate := Nat.lt_trans r.positions.1 earlier
  have states := r.states
  have tables := r.declarationTables
  have modes : DeclaredFormalModes r.spec.info := by
    rw [← r.declared]
    exact Specification.protected_modes _ _ _ _ (by
      intro routine member
      rw [r.first_fields.2.1] at member
      cases member)
  have modes : DeclaredFormalModes r.signature.info := readSignature_formal_modes _ _ _ false modes
  have interfaces := (InterfaceDomains.of_metadata r.typed (completeMetadata_valid r.complete)).of_declarations
    r.tables.2.declared.symm r.tables.2.routineDeclarations.symm
  refine ⟨Nat.le_of_lt (Nat.lt_trans r.positions.2.1 earlier), ?_, r.protected_domain.1, r.protected_domain.2,
    separate, ?_, state_bounds_from_final r.tables.1.symm r.complete,
    modes.of_declarations tables.parameters tables.routines, interfaces, ?_⟩
  · have spec : r.spec.exports.scalarNames = r.first.exports.scalarNames ∧
        r.spec.exports.booleanNames = r.first.exports.booleanNames ∧
        ApplicationPackageRoutineClosedFrames.Tables r.frame := by
      have shared : r.spec.exports = {r.first.exports with
          position := r.spec.exports.position
          «hiding» := r.spec.exports.hiding} := by
        rw [← r.declared, Specification.read_exports _ _ _ _ (by rw [r.declared]; exact r.present)]
      have tables := r.first_fields.2.2.2.2
      unfold Start.frame
      rw [shared]
      exact ⟨rfl, rfl, tables.dynamicFirst, tables.names, tables.arrayNames⟩
    obtain ⟨integers, flags⟩ := Initialization.startUnit_value_tables r.started
    have order := start_rows (modelSpecificationCalls ctx.booleans.condition)
      (sources.prefix .packageSpecification) {units := sources.units}
    rw [r.entered] at order
    have earlier := history.private_position
    have fields := ApplicationPackageRoutineClosedFrames.unitStart_tables spec.2.2 r.started
    rw [reset]
    refine ⟨⟨reframe order.order (integers.trans spec.1) (flags.trans spec.2.1) (by rw [reset] at separate; omega),
      ?_, ?_⟩, ?_, ⟨fields.dynamicFirst, fields.names, fields.arrayNames⟩⟩
    · intro item member
      rw [states] at member
      have position := (history.positions r.present).bounds item member
      rw [reset] at separate
      dsimp only at separate ⊢
      omega
    · intro row member
      change row ∈ r.outer.globals.scalarNames at member
      rw [integers] at member
      change row ∈ r.spec.exports.scalarNames at member
      rw [spec.1, r.first_fields.2.2.1] at member
      cases member
    · intro row member
      exact Or.inl (integers ▸ member)
  · rw [r.states]
    exact (OrdinaryState.StateNames.of_declarations (history.component_declarations r.present)).prefix
      (PackageNoCalls.specification_body_prefix r.valid) (specification_prefix_valid sources r.valid .packageBody)
  · rw [tables.exports, r.noExports]
    simp

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Prefix
