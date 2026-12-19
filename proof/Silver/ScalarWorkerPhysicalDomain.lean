module

public import Silver.ScalarWorkerPrefix
public import Silver.ProtectedPhysicalUnitDomains

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageFrameLayout ApplicationPackageObjectRows
open ApplicationPackageRoutineClosedFrames ApplicationPackageExportRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open MainPhysical.Application MainPhysical.WorkerScanner ActionSource
open StaticTasks

variable {ctx : CurrentTools.Context} {sources : Bundle}

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- A reached protected header suffices. Keep both frames because a
successful protected footer restores the public one before the helper.
Neither of the two body readers has to return a successful result here. -/
theorem entry_domains (s : Admission.Start ctx sources) {outer saved inner}
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true)
    (started : startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info =
      .continued outer)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) outer.globals outer.info saved inner) :
    PackageCompletion.Prefix (.packed sources .packageBody) outer.globals outer.info ∧
    PackageCompletion.Prefix (.packed sources .packageBody) inner saved := by
  have size := specification_prefix_valid sources s.valid .packageSpecification
  have bodySize := specification_prefix_valid sources s.valid .packageBody
  have first := SpecificationMetadataTypes.start ctx.booleans.condition size {units := sources.units}
    (specification_seed_typed sources s.valid.1)
  rw [s.entered] at first
  have spec := Specification.read_typed ctx.booleans.condition size s.first.exports first.2 s.first.info first.1
  rw [s.declared] at spec
  have typed := readSignature_specification_typed size s.spec.exports spec.2 s.spec.info spec.1
  let step := PackageReaders.completion (.packed sources .packageBody) (bodyLength s.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  have domain := BodyContext.domainWith BodyContext.plain_bounds ctx.booleans.condition step bodySize
    s.frame ⟨state_type_specification_header spec.2.typed _ _, guard⟩ s.signature.info typed started
  have initial := Admission.Prefix.start_fields s.entered
  have live : (Specification.read ctx.booleans.condition (sources.prefix .packageSpecification)
      s.first.exports s.first.info).exports.position ≠ 0 := by rw [s.declared]; exact s.present
  obtain ⟨history⟩ := Specification.declaration_history _ _ _ _ live
  rw [s.declared] at history
  have sig := readSignature_exec (sources.prefix .packageSpecification) s.spec.exports s.spec.info false
  have units : s.signature.info.units = sources.units := by
    apply sig.retains_units.trans
    rw [← s.declared]
    exact (Specification.read_post ..).1.trans initial.1
  have cursor := BodyContext.positionsWith BodyContext.plain_bounds (reader := ctx.booleans.condition)
    (completion := step) started
  rw [units] at cursor
  have separate : (sources.prefix .packageSpecification).length < outer.globals.position := by
    rw [sources.prefix_length s.valid .packageSpecification]
    have joined := s.valid.2.2.2.1
    have span := sources.span_bounds s.valid .packageSpecification
    omega
  have fields : s.frame.scalarNames = [] ∧ s.frame.booleanNames = [] ∧ Tables s.frame := by
    have shared : s.spec.exports = {s.first.exports with
        position := s.spec.exports.position
        «hiding» := s.spec.exports.hiding} := by
      rw [← s.declared, Specification.read_exports _ _ _ _ live]
    have tables := initial.2.2.2.2
    unfold Admission.Start.frame
    rw [shared]
    exact ⟨initial.2.2.1, initial.2.2.2.1, tables.dynamicFirst, tables.names, tables.arrayNames⟩
  obtain ⟨integers, flags⟩ := Initialization.startUnit_value_tables started
  have ints := integers.trans fields.1
  have bools := flags.trans fields.2.1
  have order : FrameOrder outer.globals := by
    unfold FrameOrder
    simp only [integerRows, flagRows, ints, bools, List.map_nil]
    exact ⟨⟨.nil, by simp⟩, ⟨.nil, by simp⟩⟩
  have states := (Admission.Prefix.header_fields started).1.trans sig.retains_states
  have positions := history.positions s.present
  have prior : PackageCompletion.Prefix (.packed sources .packageBody) outer.globals outer.info := by
    refine ⟨domain.frame, domain.metadata, unitStart_tables fields.2.2 started,
      ⟨order, ?_, ?_⟩, ?_, ?_, Nat.le_of_lt cursor.1, ?_⟩
    · intro row member
      rw [states] at member
      have span := positions.bounds row member
      omega
    · rw [ints]
      exact fun _ member => by cases member
    · rw [states]
      exact (OrdinaryState.StateNames.of_declarations (history.component_declarations s.present)).prefix
        (PackageNoCalls.specification_body_prefix s.valid) bodySize
    · rw [states]
      exact history.nonempty_bounds size first.2 first.1 s.present
    · intro i positive within
      rw [entry.empty] at within
      omega
  have advance := entry_header_progress entry cursor.2
  have before : RowsBefore outer.globals outer.info.states :=
    ⟨by simp [integerRows, ints], by simp [flagRows, bools]⟩
  have source := entry_source entry (constants := outer.globals.scalarNames)
    ⟨prior.states.order, prior.tables, fun _ member => member, prior.declarations.ordered,
      before, fun row member => Nat.lt_trans (prior.states.statesBefore row member) advance.1⟩
  have native := entry.domain bodySize domain.frame domain.metadata
  have copied : saved.states = outer.info.states := entry.name ▸ rfl
  have empty : saved.completed = 0 := by rw [entry.name]; exact entry.empty
  refine ⟨prior, native.1, native.2, source.tables, source.source, copied ▸ prior.declarations,
    copied ▸ prior.bounds, ?_, ?_⟩
  · rw [entry.position]
    exact Nat.le_trans prior.first (Nat.le_of_lt advance.1)
  · intro i positive within
    rw [empty] at within
    omega

private theorem completed_writes {text globals info expression calls rows result}
    (history : BodyFrame.Completions (Completion.step expression calls) text globals info rows result)
    (prior : CompletedFunctionWrites info) (live : result.globals.position ≠ 0) :
    CompletedFunctionWrites result.info := by
  induction history with
  | done => exact prior
  | rejected => exact False.elim (live rfl)
  | next _ advanced _ ih =>
    exact ih (PackageCompletion.next_writes prior
      (Nat.ne_of_gt (Nat.zero_lt_of_lt advanced))) live

/-- The ordinary completion sees the restored public frame, original
private table and every preceding operation. This holds before reading
the helper's signature, even if the helper then rejects. -/
theorem ordinary_domain (s : Admission.Start ctx sources) {outer result}
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true)
    (started : startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info =
      .continued outer)
    (read : BodyFrame.readBody s.step (sources.prefix .packageBody) outer.globals outer.info = result)
    (live : result.globals.position ≠ 0) :
    PackageCompletion.Prefix (.packed sources .packageBody) result.globals result.info := by
  have body := BodyFrame.readBody_source read live
  obtain ⟨_, _, _, _, entry, history, positive, _, _, _, metadata, advanced, restored⟩ := body.source
  obtain ⟨prior, entered⟩ := entry_domains s guard started entry
  have size := specification_prefix_valid sources s.valid .packageBody
  have domain := PackageReaders.completion_domain (.packed sources .packageBody) (bodyLength s.valid.1)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary size
  have native := body.domain domain size prior.reader prior.typed
  have states := body.states
  have writes := completed_writes history entered.writes positive
  refine ⟨native.1, native.2, ?_, ?_, states ▸ prior.declarations, states ▸ prior.bounds, ?_, ?_⟩
  · rw [restored]
    exact ⟨prior.tables.dynamicFirst, prior.tables.names, prior.tables.arrayNames⟩
  · rw [states, restored]
    exact ⟨reframe prior.states.order rfl rfl (Nat.le_of_lt advanced),
      fun row member => Nat.lt_trans (prior.states.statesBefore row member) advanced,
      prior.states.scalarFields⟩
  · rw [restored]
    exact Nat.le_trans prior.first (Nat.le_of_lt advanced)
  · rw [metadata]
    exact writes

end Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
