module

public import Silver.ProtectedPackageReaderTypes
public import Silver.ProtectedOrdinaryOutputFrames
public import Silver.ProtectedActionEntry
public import Silver.ProtectedComponentInitializerChecks
public import Silver.ProtectedPackageInitializers
public import Silver.ProtectedPhysicalSpecificationDomains
public import Silver.ProtectedOrdinaryEntrySources

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ConditionNative ConditionNative.Reached ControlNative.PackageBody
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackages ArrayBindings.InitializerCells
open ApplicationPackageNames
open ApplicationPackageInitializers

/-- These fields are available before a selected completion returns, including
when a later signature, body or package metadata test rejects the program. -/
structure Prefix (file : OriginalFile) (globals : ParserState) (info : PackageBindings.Metadata) : Prop where
  reader : ReaderFrame file.prefixBytes globals
  typed : info.Typed
  tables : Tables globals
  states : StateFrame info.states globals
  declarations : OrdinaryState.StateNames file.prefixBytes info.states
  bounds : ∀ row ∈ info.states, row.declaredBounds.isEmpty = false
  first : file.first ≤ globals.position
  writes : CompletedFunctionWrites info

structure LocalFrame (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) : Prop where
  objects : ObjectFields file.prefixBytes h.signature.info s.frame
  first : file.first ≤ s.frame.position
  earlier : ∀ row ∈ h.signature.info.states, row.name.first < s.frame.position

structure Header (file : OriginalFile) (h : PackageHeader) : Prop where
  localFrame : LocalFrame file h {frame := h.frame}
  within : h.catalog.library.completed ≤ h.catalog.library.routines.length
  typed : h.catalog.library.Typed
  writes : CompletedFunctionWrites h.catalog.library

theorem header {file : OriginalFile} {globals info} (size : ValidText file.prefixBytes)
    (prior : Prefix file globals info) (room : info.completed < info.routines.length)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position ≠ 0) :
    Header file (ExpressionFunctions.packageHeader file.prefixBytes globals info) := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have win : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have rows := routineFrame_source rfl rfl rfl (states ▸ prior.states) win written present
  obtain ⟨_, kept, added⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written present
  have position : h.frame.position = h.signature.header.position := added.position.trans kept.position
  have count := congrArg PackageBindings.Metadata.completed (readSignature_exec file.prefixBytes globals info true).retains_fields
  change h.signature.info.completed = info.completed at count
  have tables := readSignature_tables file.prefixBytes globals info
  refine ⟨⟨⟨packageHeader_frame size prior.reader prior.typed,
    routineFrame_closed (calls := routineFrameReaders) rfl rfl prior.tables present, rows.source.scalarFields⟩,
    position ▸ Nat.le_trans prior.first (Nat.le_of_lt order.progress), rows.source.statesBefore⟩, ?_,
    readSignature_completion_typed size globals prior.reader info prior.typed, ?_⟩
  · change h.signature.info.completed ≤ h.signature.info.routines.length
    rw [count, show h.signature.info.routines.length = info.routines.length from tables.lengths.2]
    exact Nat.le_of_lt room
  · apply prior.writes.of_prefix (Nat.le_of_eq count)
    intro i earlier
    exact (tables.otherRoutines i (by omega)).symm

theorem next_writes {text globals info expression calls}
    (prior : CompletedFunctionWrites info) (live : (Packages.ProtectedObjects.Completion.run expression calls text globals info).globals.position ≠ 0) :
    CompletedFunctionWrites (Packages.ProtectedObjects.Completion.run expression calls text globals info).info := by
  let h := ExpressionFunctions.packageHeader text globals info
  obtain ⟨room, _, _, _, arm, parsed, installed⟩ := Packages.ProtectedObjects.Completion.accepted_arm live
  have tables := (Packages.ProtectedObjects.Completion.accepted_tables live).2.2.2.1
  rw [installed] at tables ⊢
  have count : (arm.install h globals).info.completed = info.completed + 1 := rfl
  have inTable : info.completed < h.signature.info.routines.length := by
    rw [show h.signature.info.routines.length = info.routines.length from (readSignature_tables text globals info).lengths.2]
    exact room
  have newRow : (arm.install h globals).info.routineAt (info.completed + 1) = arm.routine h :=
    arm.installed_routine h globals (by
      change info.completed + 1 - 1 < h.signature.info.routines.length
      simpa only [Nat.add_one_sub_one] using inTable)
  intro i positive within fn
  change i ≤ (arm.install h globals).info.completed at within
  rw [count] at within
  by_cases newest : i = info.completed + 1
  · rw [newest, newRow] at fn ⊢
    exact (Packages.ProtectedObjects.Completion.arm_progress parsed).2 fn
  · have earlier : i ≤ info.completed := by omega
    have same : (arm.install h globals).info.routineAt i = info.routineAt i := by
      simpa only [PackageBindings.Metadata.routineAt, List.getD_eq_getElem?_getD] using
        congrArg (fun item : Option PackageBindings.Routine => item.getD {}) (tables.otherRoutines (i - 1) (by omega))
    rw [same] at fn ⊢
    exact prior i positive earlier fn

/-- The reference current completion preserves the structural domain whenever
its cursor advances. This is available before the enclosing unit accepts or
rejects, and includes both protected and ordinary completions. -/
theorem advance {file : OriginalFile} {length reader cells}
    (base : OrdinaryCalls) {globals info} (size : ValidText file.prefixBytes)
    (prior : Prefix file globals info)
    (progress : globals.position <
      (Packages.ProtectedObjects.PackageReaders.completion file length reader cells base
        file.prefixBytes globals info).globals.position) :
    let out := Packages.ProtectedObjects.PackageReaders.completion file length reader cells base
      file.prefixBytes globals info
    Prefix file out.globals out.info := by
  let out := Packages.ProtectedObjects.PackageReaders.completion file length reader cells base
    file.prefixBytes globals info
  have live : out.globals.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt progress)
  have domain := Packages.ProtectedObjects.PackageReaders.completion_domain file length reader cells base
    size globals info prior.reader prior.typed live
  have stateEq : out.info.states = info.states :=
    (Packages.ProtectedObjects.Completion.accepted_tables live).2.2.1
  have writes : CompletedFunctionWrites out.info := next_writes prior.writes live
  obtain ⟨_, _, _, _, arm, _, installed⟩ := Packages.ProtectedObjects.Completion.accepted_arm live
  change ReaderFrame file.prefixBytes out.globals ∧ out.info.Typed at domain
  change globals.position < out.globals.position at progress
  change Prefix file out.globals out.info
  rw [show out = arm.install (ExpressionFunctions.packageHeader file.prefixBytes globals info) globals
    from installed] at domain stateEq progress writes ⊢
  refine ⟨domain.1, domain.2, ⟨prior.tables.dynamicFirst, prior.tables.names, prior.tables.arrayNames⟩,
    ?_, stateEq ▸ prior.declarations, stateEq ▸ prior.bounds,
    Nat.le_trans prior.first (Nat.le_of_lt progress), writes⟩
  rw [stateEq]
  exact ⟨ApplicationPackageExportRows.reframe prior.states.order rfl rfl (Nat.le_of_lt progress),
    fun row member => Nat.lt_trans (prior.states.statesBefore row member) progress,
    prior.states.scalarFields⟩
private theorem boolean_mark (text : Source) (frame : ParserState) (info : PackageBindings.Metadata) (pos : Nat)
    (kind : (packageTypeAt text frame info pos).kind = .boolean) : (packageTypeAt text frame info pos).bounds = .full := by
  let first := skipAt text pos
  let last := nameAfter text first
  let value := functionTypeAt text frame pos
  let exportId := PackageBindings.lookupExport (metadataText text) info ⟨first, last⟩
  dsimp only [packageTypeAt] at kind ⊢
  by_cases rejected : (!PackageBindings.validName (metadataText text) ⟨first, last⟩ || decide (value.after ≠ last)) = true
  · rw [ite_eq_left rejected] at kind
    contradiction
  · rw [ite_eq_right rejected] at kind ⊢
    by_cases boolean : value.kind = .boolean
    · rw [ite_eq_left boolean]
    · rw [ite_eq_right boolean] at kind
      by_cases integerName : Named.nameIs text first last ("integer".toList.map Char.toNat) = true
      · rw [ite_eq_left integerName] at kind
        exact (boolean kind).elim
      · rw [ite_eq_right integerName] at kind
        by_cases subtype : exportId ≠ 0 ∧ (info.exportAt exportId).kind = .integerSubtype
        · rw [ite_eq_left subtype] at kind
          exact (boolean kind).elim
        · rw [ite_eq_right subtype] at kind
          contradiction


/-- The component's own type and RHS calls establish a nonempty declared
interval before a body or final metadata guard is available. -/
theorem component_bounds (reader : BooleanElaboration.Native.Reader) (text : Source) (frame : ParserState)
    (framed : ReaderFrame text frame) (info : PackageBindings.Metadata)
    (live : (Packages.ProtectedObjects.Specification.readComponent reader text frame info).frame.position ≠ 0) :
    (stateDeclaration (Packages.ProtectedObjects.Specification.readComponent reader text frame info)).declaredBounds.isEmpty = false := by
  let out := Packages.ProtectedObjects.Specification.readComponent reader text frame info
  change out.mark.bounds.isEmpty = false
  have initialized := Packages.ProtectedObjects.Specification.readComponent_initialization reader text frame framed info live
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, _, _, value, included⟩ := initialized.calls.scalar kind
    simp only [Integer.Interval.included, value, Bool.false_or, decide_eq_true_eq] at included
    dsimp only [out]
    simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not] at value ⊢
    omega
  | boolean =>
    let name := objectName text frame
    let base := Packages.ProtectedObjects.Specification.componentBase text frame info
    let colon := tokenAfter text name.after (.symbol ":")
    let constant := tokenAfter text colon (.word "constant")
    let pos := if decide (constant = 0) then colon else constant
    let mark := packageTypeAt text base info pos
    let constraint : ScalarConstraintResult := if mark.kind = .integer then scalarConstraintAt text mark.after base.scalarNames mark.bounds
      else ⟨mark.after, mark.bounds⟩
    have header := Packages.ProtectedObjects.Specification.readComponent_header reader text frame framed info live
    change ValidCursor text pos ∧ mark.after ≠ 0 ∧ ValidCursor text mark.after ∧ constraint.after ≠ 0 ∧
      out.mark = {mark with bounds := constraint.bounds} ∧ _ at header
    have written := header.2.2.2.2.1
    rw [written] at kind ⊢
    change mark.kind = .boolean at kind
    change constraint.bounds.isEmpty = false
    have concrete := boolean_mark text base info pos kind
    simp only [constraint, kind, reduceCtorEq, ↓reduceIte]
    rw [show mark.bounds = .full from concrete]
    decide

theorem object_bounds (reader : BooleanElaboration.Native.Reader) (text : Source) (frame : ParserState)
    (framed : ReaderFrame text frame) (info : PackageBindings.Metadata)
    (live : (objectStep (modelObjectCalls reader) text frame info false).frame.position ≠ 0) :
    (stateDeclaration (objectStep (modelObjectCalls reader) text frame info false)).declaredBounds.isEmpty = false := by
  let out := objectStep (modelObjectCalls reader) text frame info false
  change out.mark.bounds.isEmpty = false
  cases kind : out.mark.kind with
  | integer =>
    obtain ⟨_, _, _, value, included⟩ := (object_value_calls reader text frame framed info false live).scalar kind
    simp only [Integer.Interval.included, value, Bool.false_or, decide_eq_true_eq] at included
    dsimp only [out]
    simp only [Integer.Interval.isEmpty, decide_eq_false_iff_not] at value ⊢
    omega
  | boolean =>
    let name := objectName text frame
    let base := initializerBase text frame info name false
    let colon := tokenAfter text name.after (.symbol ":")
    let constant := tokenAfter text colon (.word "constant")
    let pos := if decide (constant = 0) then colon else constant
    let mark := packageTypeAt text base info pos
    let constraint : ScalarConstraintResult := if mark.kind = .integer then scalarConstraintAt text mark.after base.scalarNames mark.bounds
      else ⟨mark.after, mark.bounds⟩
    have header := object_header_calls reader text frame framed info false live
    change ValidCursor text pos ∧ mark.after ≠ 0 ∧ ValidCursor text mark.after ∧ constraint.after ≠ 0 ∧
      out.mark = {mark with bounds := constraint.bounds} ∧ _ at header
    have written := header.2.2.2.2.1
    rw [written] at kind ⊢
    change mark.kind = .boolean at kind
    change constraint.bounds.isEmpty = false
    have concrete := boolean_mark text base info pos kind
    simp only [constraint, kind, reduceCtorEq, ↓reduceIte]
    rw [show mark.bounds = .full from concrete]
    decide


/-- The ordinary object pass extends the same source domain, including states
whose spelling shadows a hidden private component. -/
theorem object_prefix {file : OriginalFile} (reader : BooleanElaboration.Native.Reader) {frame info}
    (size : ValidText file.prefixBytes) (prior : Prefix file frame info)
    (capacity : info.states.length ≠ PackageBindings.maxStates)
    (adv : frame.position < (objectStep (modelObjectCalls reader) file.prefixBytes frame info false).frame.position)
    (writable : (objectStep (modelObjectCalls reader) file.prefixBytes frame info false).constantObject = false) :
    let obj := objectStep (modelObjectCalls reader) file.prefixBytes frame info false
    Prefix file obj.frame {info with states := info.states ++ [stateDeclaration obj]} := by
  let text := file.prefixBytes
  let obj := objectStep (modelObjectCalls reader) text frame info false
  have live : obj.frame.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt adv)
  refine ⟨objectStep_reader_frame reader size frame prior.reader info false live,
    append_state_typed prior.typed _ (object_state_typed reader size frame prior.reader info prior.typed.2.2.2.1 false live) capacity,
    (objectStep_retains rfl live).tables prior.tables, prior.states.after_state rfl live writable,
    prior.declarations.after_state prior.states rfl live, ?_, Nat.le_trans prior.first (Nat.le_of_lt adv), prior.writes⟩
  intro row member
  rcases List.mem_append.mp member with old | newRow
  · exact prior.bounds row old
  · cases List.mem_singleton.mp newRow
    exact object_bounds reader text frame prior.reader info live

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies

/-- Only previously reached initializer frames are needed for component bounds.
The final unit metadata predicate is deliberately absent. -/
theorem ComponentReads.nonempty_bounds {reader text state objects result}
    (trace : ComponentReads reader text state objects result) (valid : ValidText text)
    (typed : Types.StateTyped text state) (accepted : result.exports.position ≠ 0) :
    ∀ object ∈ objects, (stateDeclaration object).declaredBounds.isEmpty = false := by
  induction trace with
  | rejected => exact False.elim (accepted rfl)
  | finished => simp
  | @next state following objects result step _ tail =>
    have checked := Types.component_typed reader valid state typed
    rw [step] at checked
    have positive : (readComponent reader text state.inner state.info).frame.position ≠ 0 := by
      obtain ⟨_, _, advance, same, _⟩ := accepted_component step
      rw [same] at advance
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
    intro object member
    rcases List.mem_cons.mp member with rfl | prior
    · exact ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion.component_bounds
        reader text state.inner typed.inner state.info positive
    · exact tail checked accepted object prior

theorem DeclarationHistory.nonempty_bounds {reader text frame info result}
    (history : DeclarationHistory reader text frame info result) (valid : ValidText text)
    (framed : ReaderFrame text frame) (typed : info.Typed) (accepted : result.exports.position ≠ 0) :
    ∀ state ∈ result.info.states, state.declaredBounds.isEmpty = false := by
  have started := Types.start_typed valid frame framed info typed
  rw [history.entered] at started
  have bounds := history.components.nonempty_bounds valid (history.members.typed valid started) accepted
  intro state member
  rw [(history.cells accepted).1] at member
  obtain ⟨object, included, rfl⟩ := List.mem_map.mp member
  exact bounds object included

theorem PackageHistory.nonempty_bounds {reader text info result}
    (history : PackageHistory reader text info result) (valid : ValidText text) (typed : info.Typed) :
    ∀ state ∈ result.info.states, state.declaredBounds.isEmpty = false := by
  have started := SpecificationMetadataTypes.start reader valid info typed
  rw [history.entered] at started
  cases history.origin with
  | ordinary _ empty => rw [empty]; simp
  | declared witness =>
    have reached := witness.path.typed valid started
    have fields := congrArg CellHistory.Fields.states witness.preserved
    change result.info.states = (read reader text witness.before.exports witness.before.info).info.states at fields
    rw [fields]
    exact witness.declaration.nonempty_bounds valid reached.2 reached.1 witness.accepted

end Silver.Packages.ProtectedObjects.Specification

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ApplicationUnits ApplicationAdmission ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageInitializers ApplicationPackageNames ApplicationPackageExportRows
open Packages.ProtectedObjects

/-- Before the protected pass, public bindings precede the private component
spans. The ordinary suffix needs only the inherited completion domain. -/
structure Outer (file : OriginalFile) (globals : ParserState) (info : PackageBindings.Metadata) : Prop
    extends PackageCompletion.Prefix file globals info where
  scope : PackageNoCalls.GlobalScope file.prefixBytes globals
  before : ActionSource.RowsBefore globals info.states

private theorem start_fields {c : UnitCalls} {text exports info entry}
    (entered : startUnit c text exports info = .continued entry) :
    entry.info.states = info.states ∧ entry.info.completed = info.completed ∧
      entry.globals = {exports with
        contextFirst := (info.units .packageBody).first
        position := entry.globals.position} := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact ⟨rfl, rfl, rfl⟩

/-- The actual Current specification and original body header establish the
physical workers' domains before any completion or enclosing body accepts. -/
theorem initial {sources : Bundle} {reader spec entry}
    (completion : Source → ParserState → PackageBindings.Metadata → CompletionResult)
    (valid : sources.Valid)
    (specified : Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units} = spec)
    (accepted : spec.exports.position ≠ 0)
    (guard : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) spec.exports = true)
    (entered : startUnit (unitReaders reader completion) (sources.prefix .packageBody)
      spec.exports spec.info = .continued entry) :
    Outer (.packed sources .packageBody) entry.globals entry.info := by
  have size := specification_prefix_valid sources valid .packageSpecification
  have bodySize := specification_prefix_valid sources valid .packageBody
  have seed := specification_seed_typed sources valid.1
  have type := Specification.readPackage_typed reader size {units := sources.units} seed
  rw [specified] at type
  have native : ReaderFrame (sources.prefix .packageBody) spec.exports := ⟨type.2.typed, guard⟩
  have domain := unitReaders_entry_domain reader completion bodySize spec.exports native spec.info type.1 entered
  have fields := start_fields entered
  have pos := ActionSource.unit_start_positions entered
  have units : spec.info.units = sources.units := by
    rw [← specified]
    exact Specification.readPackage_units reader (sources.prefix .packageSpecification) {units := sources.units}
  rw [units] at pos
  have separated : (sources.prefix .packageSpecification).length < entry.globals.position := by
    rw [sources.prefix_length valid .packageSpecification]
    have joined := valid.2.2.2.1
    have span := sources.span_bounds valid .packageSpecification
    omega
  have live : (Specification.readPackage reader (sources.prefix .packageSpecification)
      {units := sources.units}).exports.position ≠ 0 := specified ▸ accepted
  obtain ⟨history⟩ := Specification.readPackage_history reader (sources.prefix .packageSpecification)
    {units := sources.units} rfl rfl live
  obtain ⟨source⟩ := Specification.readPackage_export_source reader size {units := sources.units} seed live
  rw [specified] at history source
  have integers : entry.globals.scalarNames = spec.exports.scalarNames := by rw [fields.2.2]
  have flags : entry.globals.booleanNames = spec.exports.booleanNames := by rw [fields.2.2]
  have order := source.later_order accepted size seed integers flags separated
  have before : ActionSource.RowsBefore entry.globals entry.info.states := by
    rw [fields.1]
    cases history.origin with
    | ordinary _ empty => rw [empty]; exact ⟨by simp, by simp⟩
    | declared witness =>
      have publicRows := history.public_prefix source witness size seed accepted
      have before := witness.public_before publicRows.1
      exact ⟨by simpa only [integerRows, integers, publicRows.2.1] using before.1,
        by simpa only [flagRows, flags, publicRows.2.2] using before.2⟩
  have tables : Tables spec.exports := by
    rw [← specified]
    exact Specification.readPackage_tables reader (sources.prefix .packageSpecification) {units := sources.units}
  have count : entry.info.completed = 0 := by
    rw [fields.2.1, ← specified, PackageSpecification.readPackage_completed]
  have scope := PackageSpecification.selected_scope size specified accepted
  have extended : PackageNoCalls.GlobalScope (sources.prefix .packageBody) spec.exports :=
    ⟨scope.rows.extend type.2 (PackageNoCalls.specification_body_prefix valid), scope.strings,
      scope.dynamic, scope.arrays, scope.elaborated⟩
  refine ⟨⟨domain.frame, domain.metadata, unitStart_tables tables entered, ⟨order, ?_, ?_⟩,
    ?_, ?_, Nat.le_of_lt pos.1, ?_⟩, extended.unit_start entered, before⟩
  · intro row member
    rw [fields.1] at member
    have bounds := history.component_positions.bounds row member
    omega
  · intro row member state included same
    exact False.elim (Nat.ne_of_lt (before.integers _ (List.mem_map_of_mem member) state included) same)
  · rw [fields.1]
    exact (OrdinaryState.StateNames.of_declarations history.component_declarations).prefix
      (PackageNoCalls.specification_body_prefix valid) bodySize
  · rw [fields.1]
    exact history.nonempty_bounds size seed
  · intro i positive within
    rw [count] at within
    omega

/-- The original protected frame pass supplies the inner worker domain,
including arbitrary public-name shadowing and a nonempty private state table. -/
theorem inner {file : OriginalFile} {globals info saved state}
    (size : ValidText file.prefixBytes) (prior : Outer file globals info)
    (entry : BodyFrame.Entry file.prefixBytes globals info saved state) :
    PackageCompletion.Prefix file state saved := by
  have native := entry.domain size prior.reader prior.typed
  have advance := ActionSource.entry_header_progress entry prior.reader.cursor
  have source := ActionSource.entry_source entry
    (constants := globals.scalarNames)
    ⟨prior.states.order, prior.tables, fun _ member => member, prior.declarations.ordered,
      prior.before, fun cell member => Nat.lt_trans (prior.states.statesBefore cell member) advance.1⟩
  have states : saved.states = info.states := entry.name ▸ rfl
  have empty : saved.completed = 0 := by rw [entry.name]; exact entry.empty
  refine ⟨native.1, native.2, source.tables, source.source, states ▸ prior.declarations,
    states ▸ prior.bounds, ?_, ?_⟩
  · rw [entry.position]
    exact Nat.le_trans prior.first (Nat.le_of_lt advance.1)
  · intro i positive within
    rw [empty] at within
    omega

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageUnit
end
