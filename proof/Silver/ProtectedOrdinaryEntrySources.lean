module

public import Silver.ProtectedOrdinaryObjectSources
public import Silver.ProtectedActionSuffixLibrary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Compose.Expressions PackageBindings ApplicationPackageDeclarations
open ApplicationPackageObjectRows ApplicationPackageInitializers ApplicationPackageExportRows

private theorem ExportHistory.last_typed {reader text before rows last}
    (history : ExportHistory reader text before rows last) (valid : ValidText text)
    (typed : SpecificationMetadataTypes.StateTyped text before) :
    SpecificationMetadataTypes.StateTyped text last := by
  induction history with
  | ready => exact typed
  | ordinary step _ _ _ ih =>
    have next := PackageTypes.step reader valid _ typed
    rw [step] at next
    exact ih next
  | privateObject _ step _ ih =>
    have next := PackageTypes.step reader valid _ typed
    rw [step] at next
    exact ih next

/-- The actual public inventory is ordered at any later source cursor with
the same visible bindings. Private component rows are never added to it. -/
theorem ExportSource.later_order {reader text info result frame}
    (source : ExportSource reader text info result) (accepted : result.exports.position ≠ 0)
    (valid : ValidText text) (typed : info.Typed)
    (integers : frame.scalarNames = result.exports.scalarNames)
    (flags : frame.booleanNames = result.exports.booleanNames)
    (later : text.length < frame.position) : FrameOrder frame := by
  have initial : ConstantRangeRows ⟨Integer.emptyRanges, Integer.emptyRanges⟩ source.first.exports.scalarNames := by
    simp only [source.first_empty.1, ConstantRangeRows, List.not_mem_nil, false_implies, implies_true]
  have ordered := (source.history.seed_rows source.first_order initial).1
  have last := source.history.last_typed valid (source.first_typed valid typed)
  have bounded := last.2.cursor
  change source.last.exports.position ≤ text.length + 1 at bounded
  exact reframe ordered (integers.trans (source.tables accepted).1.symm)
    (flags.trans (source.tables accepted).2.symm) (by omega)

theorem PackageHistory.public_before_components {reader text info result}
    (history : PackageHistory reader text info result)
    (source : ExportSource reader text info result) (valid : ValidText text)
    (typed : info.Typed) (accepted : result.exports.position ≠ 0) :
    ∀ row ∈ result.exports.scalarNames, ∀ state ∈ result.info.states,
      row.first < state.name.first := by
  cases history.origin with
  | ordinary _ empty => simp only [empty, List.not_mem_nil, false_implies, implies_true]
  | declared witness =>
    have publicRows := history.public_prefix source witness valid typed accepted
    intro row member state included
    rw [publicRows.2.1] at member
    exact (witness.public_before publicRows.1).1 _ (List.mem_map_of_mem member) state included

end Silver.Packages.ProtectedObjects.Specification

namespace Silver.ApplicationPackageFrameLayout.OrdinaryState
open Compose Compose.Expressions PackageBindings ApplicationPackageNames

/-- Appending source bytes preserves the same valid defining spans. The
complete destination text remains within its declared source capacity. -/
theorem StateNames.prefix {before after states} (source : StateNames before states)
    (prefixOf : before <+: after) (valid : ValidText after) : StateNames after states := by
  refine ⟨source.ordered, ?_⟩
  intro state member
  have named := source.names state member
  obtain ⟨positive, ordered, bounded⟩ := (Native.validName_domain named).2
  obtain ⟨rest, rfl⟩ := prefixOf
  have slice : (metadataText (before ++ rest)).slice state.name.first (state.name.after - 1) =
      (metadataText before).slice state.name.first (state.name.after - 1) := by
    unfold metadataText ApplicationUnits.Native.SourceValue.slice
    have offset : ((state.name.first : Int) - 1).toNat = state.name.first - 1 := by omega
    rw [offset, List.drop_append_of_le_length (by omega : state.name.first - 1 ≤ before.length)]
    rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
  simp only [PackageBindings.validName, Bool.and_eq_true, decide_eq_true_eq, metadataText] at named ⊢
  refine ⟨⟨trivial, valid.1, valid.2, positive, ordered, ?_⟩, ?_⟩
  · simp only [List.length_append]
    omega
  · rw [show ({first := 1, bytes := before ++ rest} : PackageBindings.Text).slice
      state.name.first (state.name.after - 1) =
      ({first := 1, bytes := before} : PackageBindings.Text).slice state.name.first (state.name.after - 1) from slice]
    exact named.2

end Silver.ApplicationPackageFrameLayout.OrdinaryState

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageRoutineClosedFrames ApplicationPackageInitializers
open ApplicationPackageRoutineResults
open ScalarFunctions ScalarFunctions.Initializers
open Packages.ProtectedObjects ActionSource OrdinarySource

/-- The public source frame before either body route contains only public
constants. Hidden components keep their original defining spans and domains. -/
theorem ParsedPackage.outer_frame_source {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    FrameSource parsed.specification.exports.scalarNames parsed.actionOuter.info.states parsed.actionOuter.globals := by
  obtain ⟨specified⟩ := parsed.export_source valid
  obtain ⟨states, outer, separate, _⟩ := parsed.action_outer_source valid
  have integers : parsed.actionOuter.globals.scalarNames = parsed.specification.exports.scalarNames := by rw [outer]
  have flags : parsed.actionOuter.globals.booleanNames = parsed.specification.exports.booleanNames := by rw [outer]
  have order := specified.later_order parsed.specificationAccepted
    (specification_prefix_valid sources valid .packageSpecification) (specification_seed_typed sources valid.1)
    integers flags separate
  have before := parsed.specificationHistory.public_before_components specified
    (specification_prefix_valid sources valid .packageSpecification) (specification_seed_typed sources valid.1)
    parsed.specificationAccepted
  refine ⟨⟨order, ?_, ?_⟩, ?_, unitStart_tables parsed.export_tables parsed.action_outer_started⟩
  · intro state member
    rw [states] at member
    have bounds := parsed.component_positions.bounds state member
    omega
  · intro row member state included same
    rw [integers] at member
    rw [states] at included
    exact False.elim (Nat.ne_of_lt (before row member state included) same)
  · intro row member
    exact Or.inl (integers ▸ member)

theorem ParsedPackage.outer_state_names {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    OrdinaryState.StateNames (sources.prefix .packageBody) parsed.actionOuter.info.states := by
  rw [(parsed.action_outer_source valid).1]
  exact (OrdinaryState.StateNames.of_declarations parsed.specificationHistory.component_declarations).prefix
    (PackageNoCalls.specification_body_prefix valid) (specification_prefix_valid sources valid .packageBody)

/-- Metadata facts for any actually reached ordinary source frame. The final
validator supplies declaration domains, while the source history supplies
visibility and identifying bytes independently of callable semantics. -/
theorem ParsedPackage.reached_routine_sources {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid)
    {globals : ParserState} {info : Metadata}
    (frame : FrameSource parsed.specification.exports.scalarNames info.states globals)
    (native : ReaderFrame (sources.prefix .packageBody) globals) (typed : info.Typed)
    (names : OrdinaryState.StateNames (sources.prefix .packageBody) info.states)
    (tables : DeclarationTables parsed.specification.info info)
    (included : ∀ state ∈ info.states, state ∈ parsed.body.info.states)
    (separated : (sources.prefix .packageSpecification).length < globals.position)
    (started : (sources.units .packageBody).first ≤ globals.position) :
    RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
      (sources.prefix .packageBody) globals info := by
  have domains := parsed.native_domains valid
  have complete := parsed.complete
  simp only [completeMetadata, Bool.and_eq_true] at complete
  have metadata := complete.1.1.1
  have finalInterfaces := InterfaceDomains.of_metadata domains.2.2 metadata
  have declared : DeclaredFormalModes parsed.specification.info := by
    rw [← parsed.specified]
    exact Specification.readPackage_formal_modes reader (sources.prefix .packageSpecification) _
      (by intro routine member; cases member)
  have allTables := parsed.declaration_tables
  have units : parsed.body.info.units = sources.units := by
    have retained := parsed.history.units
    change parsed.body.info.units = parsed.specification.info.units at retained
    rw [retained, ← parsed.specified]
    exact Specification.readPackage_units reader (sources.prefix .packageSpecification) {units := sources.units}
  refine ⟨frame, native, typed, separated, names, ?_,
    declared.of_declarations tables.parameters tables.routines,
    finalInterfaces.of_declarations (tables.parameters.trans allTables.parameters.symm)
      (tables.routines.trans allTables.routines.symm), ?_⟩
  · intro state member
    exact state_bounds_of_metadata metadata state (included state member)
  · intro item member
    have finalMember : item ∈ parsed.body.info.exports := by
      rw [allTables.exports, ← tables.exports]
      exact member
    have before := metadata_exports_before_body metadata item finalMember
    rw [units] at before
    exact Nat.lt_of_lt_of_le before started

end Silver.ApplicationAdmission.Current
