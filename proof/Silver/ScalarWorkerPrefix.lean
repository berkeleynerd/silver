module

public import Silver.ScalarWorkerAdmission
public import Silver.ProtectedOrdinaryEntrySources
public import Silver.ProtectedOrdinaryRoutineSources

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageObjectRows
open ApplicationPackageRoutineSources ApplicationPackageExportRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence.Mixed.PackageBody (Body)
open MainPhysical.Application ActionSource ActionRuntime

open StaticTasks ApplicationPackageNames

structure Prefix (ctx : CurrentTools.Context) (sources : Bundle) extends Reading ctx sources where
  complete : completeMetadata (metadataText (sources.pool.take sources.used)) completed.info = true

variable {ctx : CurrentTools.Context} {sources : Bundle}

def Inventory.prefix (a : Inventory ctx sources) : Prefix ctx sources :=
  ⟨a.original, a.complete⟩

namespace Prefix
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

abbrev locals (r : Prefix ctx sources) :=
  Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) (bodyLength r.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary

theorem body (r : Prefix ctx sources) :
    BodyFrame.BodyRead r.step (sources.prefix .packageBody) r.outer.globals r.outer.info r.protectedBody :=
  BodyFrame.readBody_source r.read r.closed

theorem declaration (r : Prefix ctx sources) :
    Nonempty (Specification.DeclarationHistory ctx.booleans.condition (sources.prefix .packageSpecification)
      r.first.exports r.first.info r.spec) := by
  rw [← r.declared]
  exact Specification.declaration_history _ _ _ _ (by rw [r.declared]; exact r.present)

theorem first_typed (r : Prefix ctx sources) :
    SpecificationMetadataTypes.StateTyped (sources.prefix .packageSpecification) r.first := by
  have start := SpecificationMetadataTypes.start ctx.booleans.condition
    (specification_prefix_valid sources r.valid .packageSpecification) {units := sources.units}
    (specification_seed_typed sources r.valid.1)
  rwa [r.entered] at start

theorem start_fields {calls : SpecificationCalls} {text units first}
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

theorem first_fields (r : Prefix ctx sources) :
    r.first.info.units = sources.units ∧ r.first.info.routines = [] ∧
    r.first.exports.scalarNames = [] ∧ r.first.exports.booleanNames = [] ∧
    ApplicationPackageRoutineClosedFrames.Tables r.first.exports :=
  start_fields r.entered

theorem header_fields {calls : UnitCalls} {text exports info outer}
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


theorem retained (r : Prefix ctx sources) :
    r.signature.info.states = r.spec.info.states ∧
    r.signature.info.units = sources.units ∧ r.signature.info.protectedRoutineCount = 3 := by
  have sig := readSignature_exec (sources.prefix .packageSpecification) r.spec.exports r.spec.info false
  have units : r.spec.info.units = sources.units := by
    rw [← r.declared]
    exact (Specification.read_post ..).1.trans r.first_fields.1
  exact ⟨sig.retains_states, sig.retains_units.trans units,
    (congrArg Metadata.protectedRoutineCount sig.retains_fields).trans r.three⟩

theorem states (r : Prefix ctx sources) : r.protectedBody.info.states = r.spec.info.states :=
  r.body.states.trans ((header_fields r.started).1.trans r.retained.1)

theorem declarationTables (r : Prefix ctx sources) : DeclarationTables r.signature.info r.protectedBody.info :=
  (start_declarations r.started).trans (body_declarations r.body)

theorem tables (r : Prefix ctx sources) :
    r.completed.info.states = r.protectedBody.info.states ∧ CompletedTables r.protectedBody.info r.completed.info := by
  have live := r.done
  rw [← r.ordinary] at live ⊢
  have accepted := Completion.accepted_tables live
  exact ⟨accepted.2.2.1, accepted.2.2.2.1⟩

theorem noExports (r : Prefix ctx sources) : r.signature.info.exports = [] := by
  have roles := r.roles
  simp only [signatures, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at roles
  exact roles.1.1.1.1.1.1.1.1.1.1

theorem outer_domain (r : Prefix ctx sources) :
    UnitDomain (sources.prefix .packageBody) r.outer := by
  have size := specification_prefix_valid sources r.valid .packageSpecification
  have spec := Specification.read_typed ctx.booleans.condition size
    r.first.exports r.first_typed.2 r.first.info r.first_typed.1
  rw [r.declared] at spec
  have typed := readSignature_specification_typed size r.spec.exports spec.2 r.spec.info spec.1
  exact BodyContext.domainWith BodyContext.plain_bounds ctx.booleans.condition
    (PackageReaders.completion (.packed sources .packageBody) (bodyLength r.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
    (specification_prefix_valid sources r.valid .packageBody) r.frame
    ⟨state_type_specification_header spec.2.typed _ _, r.bodyState⟩ r.signature.info typed r.started

theorem protected_domain (r : Prefix ctx sources) :
    ReaderFrame (sources.prefix .packageBody) r.protectedBody.globals ∧ r.protectedBody.info.Typed := by
  have size := specification_prefix_valid sources r.valid .packageBody
  have domain := PackageReaders.completion_domain (.packed sources .packageBody) (bodyLength r.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary size
  exact r.body.domain domain size r.outer_domain.frame r.outer_domain.metadata

theorem typed (r : Prefix ctx sources) : r.completed.info.Typed := by
  have domain := PackageReaders.completion_domain (.packed sources .packageBody) (bodyLength r.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
    (specification_prefix_valid sources r.valid .packageBody)
  have live := r.done
  rw [← r.ordinary] at live ⊢
  exact (domain _ _ r.protected_domain.1 r.protected_domain.2 live).2

theorem schema (r : Prefix ctx sources) : r.spec.info.stateSchema.Valid := by
  have ready := r.completed.info.stateSchema_valid r.typed (completeMetadata_valid r.complete)
  rwa [state_schema_equal (r.tables.1.trans r.states)] at ready

theorem positions (r : Prefix ctx sources) :
    (sources.prefix .packageSpecification).length < r.outer.globals.position ∧
    (sources.units .packageBody).first < r.outer.globals.position ∧
    r.outer.globals.position ≤ (sources.prefix .packageBody).length + 1 := by
  have cursor := BodyContext.positionsWith BodyContext.plain_bounds (reader := ctx.booleans.condition)
    (completion := PackageReaders.completion (.packed sources .packageBody) (bodyLength r.valid.1)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary) r.started
  rw [r.retained.2.1] at cursor
  refine ⟨?_, cursor⟩
  rw [sources.prefix_length r.valid .packageSpecification]
  have joined := r.valid.2.2.2.1
  have span := sources.span_bounds r.valid .packageSpecification
  omega

theorem entry_sources (r : Prefix ctx sources) {saved inner}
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
  change r.outer.globals.scalarNames = r.spec.exports.scalarNames at integers
  change r.outer.globals.booleanNames = r.spec.exports.booleanNames at booleans
  have scalarRows := integers.trans fields.1
  have flagBindings := booleans.trans fields.2.1
  have order := start_rows (modelSpecificationCalls ctx.booleans.condition)
    (sources.prefix .packageSpecification) {units := sources.units}
  rw [r.entered] at order
  have earlier := history.private_position
  have boundary := r.positions
  have header := entry_header_progress entry boundary.2.2
  have states := (header_fields r.started).1.trans r.retained.1
  refine ⟨reframe order.order scalarRows flagBindings (by omega),
    ApplicationPackageRoutineClosedFrames.unitStart_tables (show ApplicationPackageRoutineClosedFrames.Tables r.frame from ⟨fields.2.2.dynamicFirst, fields.2.2.names, fields.2.2.arrayNames⟩) r.started, ?_, ?_, ?_, ?_⟩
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

theorem routine_sources (r : Prefix ctx sources) {saved inner}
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
  have privateTables : DeclarationTables r.signature.info saved :=
    (start_declarations r.started).trans (by rw [entry.name]; exact ⟨rfl, rfl, rfl⟩)
  have states := (header_fields r.started).1.trans r.retained.1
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
  have modes : DeclaredFormalModes r.signature.info := readSignature_formal_modes _ _ _ false modes
  have interfaces := (InterfaceDomains.of_metadata r.typed (completeMetadata_valid r.complete)).of_declarations
    r.tables.2.declared.symm r.tables.2.routineDeclarations.symm
  have tables := r.declarationTables
  refine ⟨by rw [cursor]; exact Nat.le_trans (Nat.le_of_lt bounds.2.1) (Nat.le_of_lt header.1),
    entry_source entry (r.entry_sources entry), entered.1, entered.2, ?_,
    OrdinaryState.StateNames.of_declarations
      (entry_declarations entry declarations (PackageNoCalls.specification_body_prefix r.valid)),
    state_bounds_from_final (savedStates.trans (r.tables.1.trans r.states).symm) r.complete,
    modes.of_declarations privateTables.parameters privateTables.routines,
    interfaces.of_declarations (privateTables.parameters.trans tables.parameters.symm)
      (privateTables.routines.trans tables.routines.symm), ?_⟩
  · rw [cursor]
    exact Nat.lt_trans bounds.1 header.1
  · rw [privateTables.exports, r.noExports]
    simp

end Prefix
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
