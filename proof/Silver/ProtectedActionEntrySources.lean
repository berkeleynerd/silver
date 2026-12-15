module

public import Silver.ProtectedActionFrameSource
public import Silver.ProtectedComponentPositions
public import Silver.ProtectedSpecificationPublicPrefix
public import Silver.ProtectedApplicationExports

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions PackageBindings ApplicationPackageNames ApplicationPackageBodies
open ApplicationPackageObjectRows

/-- Successful original header readers retain a positive incoming cursor
and advance within the same source. This is independent of body semantics. -/
private structure CursorStep (text : Source) (start stop : Nat) : Prop where
  incoming : stop ≠ 0 → start ≠ 0
  advances : stop ≠ 0 → start ≤ text.length + 1 → start < stop ∧ stop ≤ text.length + 1

private theorem CursorStep.follow {text start middle stop}
    (first : CursorStep text start middle) (next : CursorStep text middle stop) :
    CursorStep text start stop := by
  refine ⟨fun present => first.incoming (next.incoming present), ?_⟩
  intro present bounded
  have before := first.advances (next.incoming present) bounded
  have after := next.advances present before.2
  exact ⟨Nat.lt_trans before.1 after.1, after.2⟩

private theorem fixed_step (text : Source) (position : Nat) (spelling : String) (word : Bool)
    (nonempty : 0 < spelling.toList.length) : CursorStep text position (fixedAfter text position spelling word) :=
  ⟨fixedAfter_nonzero, fun present _ => fixed_window nonempty present⟩

private theorem name_step (text : Source) (position : Nat) :
    CursorStep text position (nameAfter text (skipAt text position)) := by
  constructor
  · intro present zero
    have live := (model_name_advances text _ present).1
    simp [zero, skipAt] at live
  · intro present bounded
    have named := model_name_advances text _ present
    exact ⟨Nat.lt_of_le_of_lt (skipAt_advances text position bounded (Nat.ne_of_gt named.1)) named.2,
      model_name_valid text _⟩

private theorem word_step (text : Source) (position : Nat) (word : String) :
    CursorStep text position (packageWord text position word) := by
  dsimp only [packageWord]
  split
  · exact name_step text position
  · exact ⟨fun absent => False.elim (absent rfl), fun absent => False.elim (absent rfl)⟩

private theorem pragma_step (text : Source) (position : Nat) :
    CursorStep text position (sparkPragmaAfter text position) :=
  (((((fixed_step text position "pragma" true (by decide)).follow
    (fixed_step text _ "spark_mode" true (by decide))).follow
    (fixed_step text _ "(" false (by decide))).follow
    (fixed_step text _ "on" true (by decide))).follow
    (fixed_step text _ ")" false (by decide))).follow
    (fixed_step text _ ";" false (by decide))

private def bodyCursor (text : Source) (info : Metadata) : Nat :=
  sparkPragmaAfter text (tokenAfter text (nameAfter text (skipAt text
    (packageWord text (packageWord text (Names.readContext text (info.units .packageBody).first 0 0).after
      "package") "body"))) (.word "is"))

private theorem body_cursor_step (text : Source) (info : Metadata) :
    CursorStep text (Names.readContext text (info.units .packageBody).first 0 0).after (bodyCursor text info) :=
  ((((word_step text _ "package").follow (word_step text _ "body")).follow
    (name_step text _)).follow (fixed_step text _ "is" true (by decide))).follow (pragma_step text _)

private theorem unit_start_fields {calls : UnitCalls} {text : Source} {exports : ParserState}
    {info : Metadata} {state : UnitState}
    (entered : startUnit calls text exports info = .continued state) :
    state.info.states = info.states ∧
      state.globals = {exports with
        contextFirst := (info.units .packageBody).first
        position := state.globals.position} := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · cases entered
      exact ⟨rfl, rfl⟩

private theorem unit_start_position {calls : UnitCalls} {text : Source} {exports : ParserState}
    {info : Metadata} {state : UnitState}
    (entered : startUnit calls text exports info = .continued state) :
    state.globals.position = calls.sparkPragmaAfter text (calls.takeToken text
      (calls.nameAfter text (calls.skipAt text (calls.packageWord text
        (calls.packageWord text (calls.readContext text (info.units .packageBody).first).after
          "package") "body"))) (.word "is")) ∧ state.globals.position ≠ 0 := by
  dsimp only [startUnit] at entered
  split at entered
  · contradiction
  · split at entered
    · contradiction
    · rename_i present
      cases entered
      exact ⟨rfl, present⟩

/-- The current header uses the same original context and token readers for
both body routes. No ordinary-specification execution is substituted here. -/
theorem unit_start_positions {reader : BooleanElaboration.Native.Reader}
    {completion : Source → ParserState → Metadata → CompletionResult}
    {text : Source} {exports : ParserState} {info : Metadata} {state : UnitState}
    (entered : startUnit (unitReaders reader completion) text exports info = .continued state) :
    (info.units .packageBody).first < state.globals.position ∧ state.globals.position ≤ text.length + 1 := by
  have position : state.globals.position = bodyCursor text info ∧ state.globals.position ≠ 0 := by
    simpa only [unitReaders, bodyCursor] using unit_start_position entered
  have live : bodyCursor text info ≠ 0 := position.1 ▸ position.2
  have path := body_cursor_step text info
  have contextLive := path.incoming live
  have contextBefore := Names.readContext_after contextLive
  have moved := path.advances live (Names.readContext_bound text (info.units .packageBody).first 0 0)
  rw [position.1]
  exact ⟨Nat.lt_of_le_of_lt contextBefore moved.1, moved.2⟩

private theorem protected_cursor_step (text : Source) (position : Nat) :
    CursorStep text position (tokenAfter text (BodyFrame.headerName text position).after (.word "is")) :=
  (((word_step text position "protected").follow (word_step text _ "body")).follow
    (name_step text _)).follow (fixed_step text _ "is" true (by decide))

theorem entry_header_progress {text outer info saved inner}
    (entry : BodyFrame.Entry text outer info saved inner) (bounded : outer.position ≤ text.length + 1) :
    outer.position < tokenAfter text (BodyFrame.headerName text outer.position).after (.word "is") ∧
      tokenAfter text (BodyFrame.headerName text outer.position).after (.word "is") ≤ text.length + 1 :=
  (protected_cursor_step text outer.position).advances entry.starts bounded

end Silver.Packages.ProtectedObjects.ActionSource

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions ApplicationPackageBodies ApplicationPackageDeclarations ApplicationUnits
open ApplicationPackageUnit.Native ApplicationPackageObjectRows ApplicationPackageFrameLayout ApplicationPackageExportRows
open ScalarFunctions.Initializers Packages.ProtectedObjects ActionSource

/-- The exact public frame immediately before the current protected-body
dispatch, as installed by the original native package header. -/
def ParsedPackage.actionOuter {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) : UnitState :=
  let unit := PackageReaders.unitCalls file length reader cells base
  let locals := MainPhysical.Application.unitLocals ambient (sources.prefix .packageBody)
    parsed.specification.exports parsed.specification.info
  stateAt (prefixStep unit (initializedLocals unit locals)).locals .objects

theorem ParsedPackage.action_outer_started {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    startUnit (PackageReaders.unitCalls file length reader cells base) (sources.prefix .packageBody)
      parsed.specification.exports parsed.specification.info = .continued parsed.actionOuter := by
  let unit := PackageReaders.unitCalls file length reader cells base
  let locals := MainPhysical.Application.unitLocals ambient (sources.prefix .packageBody)
    parsed.specification.exports parsed.specification.info
  have accepted : (PackageUnit.read unit locals).accepted = true := by
    change (PackageReaders.readUnit file length reader cells base ambient (sources.prefix .packageBody)
      parsed.specification.exports parsed.specification.info).accepted = true
    rw [parsed.parsed]
    exact parsed.bodyAccepted
  have running := PackageUnit.accepted_header accepted
  have started := startUnit_simulation unit locals
  simp only [running, Bool.false_eq_true, ite_false] at started
  have textAt : locals .source "text" = sources.prefix .packageBody := by
    simp [locals, MainPhysical.Application.unitLocals, ApplicationNative.Locals.set]
  have exportsAt : locals .state "exports" = parsed.specification.exports := by
    simp [locals, MainPhysical.Application.unitLocals, ApplicationNative.Locals.set]
  have infoAt : locals .metadata "info" = parsed.specification.info := by
    simp [locals, MainPhysical.Application.unitLocals]
  rw [textAt, exportsAt, infoAt] at started
  exact started

/-- The packed source boundary and the accepted physical header establish
strict separation from every specification byte, retaining the public tables
and initialized component metadata at this actual outer frame. -/
theorem ParsedPackage.action_outer_source {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    parsed.actionOuter.info.states = parsed.specification.info.states ∧
      parsed.actionOuter.globals = {parsed.specification.exports with
        contextFirst := (parsed.specification.info.units .packageBody).first,
        position := parsed.actionOuter.globals.position} ∧
      (sources.prefix .packageSpecification).length < parsed.actionOuter.globals.position ∧
      parsed.actionOuter.globals.position ≤ (sources.prefix .packageBody).length + 1 := by
  have entered := parsed.action_outer_started
  have fields := ActionSource.unit_start_fields entered
  have cursor := ActionSource.unit_start_positions (reader := reader)
    (completion := PackageReaders.completion file length reader cells base) entered
  have units : parsed.specification.info.units = sources.units := by
    rw [← parsed.specified]
    exact Specification.readPackage_units reader (sources.prefix .packageSpecification) {units := sources.units}
  have afterSpec : (sources.prefix .packageSpecification).length < (sources.units .packageBody).first := by
    rw [sources.prefix_length valid .packageSpecification]
    have joined := valid.2.2.2.1
    have span := sources.span_bounds valid .packageSpecification
    omega
  have afterBody : (sources.units .packageBody).first < parsed.actionOuter.globals.position := by
    rw [← units]
    exact cursor.1
  exact ⟨fields.1, fields.2, Nat.lt_trans afterSpec afterBody, cursor.2⟩

theorem ParsedPackage.export_source {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    Nonempty (Specification.ExportSource reader (sources.prefix .packageSpecification)
      {units := sources.units} parsed.specification) := by
  have accepted : (Specification.readPackage reader (sources.prefix .packageSpecification)
      {units := sources.units}).exports.position ≠ 0 := by
    rw [parsed.specified]
    exact parsed.specificationAccepted
  have source := Specification.readPackage_export_source reader
    (specification_prefix_valid sources valid .packageSpecification) {units := sources.units}
    (specification_seed_typed sources valid.1) accepted
  rwa [parsed.specified] at source

/-- Every EntrySources field comes from this Current specification and body
header. The private entry supplies its accepted header and nonempty component
count; component ordering and callable safety are not additional premises. -/
theorem ParsedPackage.action_entry_sources {reader file length cells base ambient calls sources result saved inner}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) parsed.actionOuter.globals
      parsed.actionOuter.info saved inner) :
    EntrySources (sources.prefix .packageBody) parsed.specification.exports.scalarNames
      parsed.actionOuter.globals parsed.actionOuter.info := by
  obtain ⟨states, outer, separate, bounded⟩ := parsed.action_outer_source valid
  have nonempty : 0 < parsed.specification.info.states.length := by
    have count := entry.components
    rw [states] at count
    omega
  obtain ⟨source⟩ := parsed.export_source valid
  cases origin : parsed.specificationHistory.origin with
  | ordinary _ empty =>
    rw [empty] at nonempty
    exact False.elim (Nat.not_lt_zero _ nonempty)
  | declared witness =>
    obtain ⟨order, integers, flags⟩ := parsed.specificationHistory.public_prefix source witness
      (specification_prefix_valid sources valid .packageSpecification)
      (specification_seed_typed sources valid.1) parsed.specificationAccepted
    have positions := witness.positions
    have before := witness.public_before order
    have scalarRows : parsed.actionOuter.globals.scalarNames = witness.before.exports.scalarNames := by
      rw [outer]
      exact integers
    have booleanRows : parsed.actionOuter.globals.booleanNames = witness.before.exports.booleanNames := by
      rw [outer]
      exact flags
    have first : parsed.specification.info.stateAt 1 ∈ parsed.specification.info.states :=
      parsed.specification.info.stateAt_mem 1 (by omega) (by omega)
    have firstBounds := positions.bounds _ first
    have cursor : witness.before.exports.position ≤ parsed.actionOuter.globals.position := by omega
    have header := entry_header_progress entry bounded
    refine ⟨reframe order scalarRows booleanRows cursor, ?_, ?_, ?_, ?_, ?_⟩
    · exact ApplicationPackageRoutineClosedFrames.unitStart_tables
        parsed.export_tables parsed.action_outer_started
    · intro row member
      rw [outer] at member
      exact member
    · rw [states]
      exact positions.ordered
    · constructor
      · simpa only [integerRows, scalarRows, states] using before.1
      · simpa only [flagRows, booleanRows, states] using before.2
    · intro cell member
      have span := positions.bounds cell (states ▸ member)
      exact Nat.lt_trans (Nat.lt_of_lt_of_le span.2.1 span.2.2) (Nat.lt_trans separate header.1)

/-- The complete actual entry now constructs the private structural frame
needed by current action initializer proofs. -/
theorem ParsedPackage.action_frame_source {reader file length cells base ambient calls sources result saved inner}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid)
    (entry : BodyFrame.Entry (sources.prefix .packageBody) parsed.actionOuter.globals
      parsed.actionOuter.info saved inner) : FrameSource parsed.specification.exports.scalarNames saved.states inner :=
  entry_source entry (parsed.action_entry_sources valid entry)

end Silver.ApplicationAdmission.Current
