module

public import Silver.ProtectedOrdinaryEntrySources

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageInitializers
open ActionSource

/-- The protected footer restores the public source frame. Its checked
operations retain all declaration domains and defining identities. -/
theorem after_protected_sources {expression calls specText constants text globals info result}
    (body : BodyFrame.BodyRead (Completion.step expression calls) text globals info result)
    (domain : BodyFrame.CompletionDomain (Completion.step expression calls).read text)
    (valid : ValidText text) (prior : RoutineSources specText constants text globals info) :
    RoutineSources specText constants text result.globals result.info := by
  have native := body.domain domain valid prior.reader prior.typed
  have tables := body_declarations body
  have states := body.states
  obtain ⟨saved, inner, rows, ended, entry, history, live, completed, count, named, metadata, advanced, restored⟩ := body.source
  refine ⟨?_, native.1, native.2, ?_, ?_, ?_,
    prior.declared.of_declarations tables.parameters tables.routines,
    prior.interfaces.of_declarations tables.parameters tables.routines, ?_⟩
  · rw [states, restored]
    exact prior.frame.at_position (Nat.le_of_lt advanced)
  · rw [restored]
    exact Nat.lt_trans prior.separated advanced
  · rw [states]
    exact prior.declarations
  · rw [states]
    exact prior.bounds
  · intro item member
    rw [tables.exports] at member
    rw [restored]
    exact Nat.lt_trans (prior.exports item member) advanced

/-- The ordinary object loop appends its actual state rows to the current
source frame. No global uniqueness of spelling across scopes is required. -/
theorem object_routine_sources {reader : BooleanElaboration.Native.Reader} {calls : UnitCalls}
    {specText constants text before rows after}
    (history : StateObjects calls text before rows after)
    (original : ∀ row ∈ rows, calls.objectAt text row.before.globals row.before.info false =
      objectStep (modelObjectCalls reader) text row.before.globals row.before.info false)
    (domain : PackageUnit.ObjectDomain calls text)
    (prior : RoutineSources specText constants text before.globals before.info)
    (bounds : ∀ state ∈ after.info.states, state.declaredBounds.isEmpty = false) :
    RoutineSources specText constants text after.globals after.info := by
  have native := object_domains history domain ⟨prior.reader, prior.typed⟩
  have frame := object_frame_sources history original prior.frame prior.declarations
  have tables := objects_declarations history
  have cursor := history.cursor_order.1
  refine ⟨frame.1, native.frame, native.metadata, Nat.lt_of_lt_of_le prior.separated cursor,
    frame.2, bounds, prior.declared.of_declarations tables.parameters tables.routines,
    prior.interfaces.of_declarations tables.parameters tables.routines, ?_⟩
  intro item member
  rw [tables.exports] at member
  exact Nat.lt_of_lt_of_le (prior.exports item member) cursor

end Silver.Packages.ProtectedObjects.OrdinarySource

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageUnit.Native
open ScalarFunctions ScalarFunctions.Initializers
open Packages.ProtectedObjects ActionSource OrdinarySource

theorem current_unit_calls (file : Occurrence.OriginalFile)
    (length : file.prefixBytes.length ≤ maxSourceLength) (reader : BooleanElaboration.Native.Reader)
    (cells : ArrayBindings.InitializerCells.Storage) (base : ExpressionFunctions.PackageNative.OrdinaryCalls) :
    {PackageReaders.unitCalls file length reader cells base with
      completionAt := (Completion.step (MainPhysical.expression file)
        (PackageReaders.completionCalls file length reader cells base)).read} =
      PackageReaders.unitCalls file length reader cells base := by
  unfold PackageReaders.unitCalls
  rfl

theorem header_text (calls : UnitCalls) (locals : ApplicationNative.Locals) :
    (prefixStep calls (initializedLocals calls locals)).locals .source "text" = locals .source "text" :=
  (prefixStep_stable calls (initializedLocals calls locals)).1.trans (initializedLocals_fields calls locals).1

/-- Expose the same actual source prefix without evaluating the large
physical callback record in each later history consumer. -/
def ParsedPackage.sourceSuffix {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    PackageUnit.SuffixHistory (PackageReaders.unitCalls file length reader cells base)
      (sources.prefix .packageBody) parsed.history.before parsed.body := by
  have history := parsed.history.suffix
  dsimp only at history
  rw [current_unit_calls, header_text] at history
  exact history

theorem ParsedPackage.source_route {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    let step := Completion.step (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base)
    let body := BodyFrame.readBody step (sources.prefix .packageBody) parsed.actionOuter.globals parsed.actionOuter.info
    (parsed.actionOuter.info.protectedObject = {} ∧ parsed.history.before = parsed.actionOuter) ∨
      (parsed.actionOuter.info.protectedObject ≠ {} ∧ BodyFrame.BodyRead step (sources.prefix .packageBody)
        parsed.actionOuter.globals parsed.actionOuter.info body ∧
        parsed.history.before = ⟨body.globals, body.info, .objects⟩) := by
  have route := parsed.history.route
  dsimp only at route
  rw [current_unit_calls, header_text] at route
  exact route

theorem ParsedPackage.outer_first {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    (sources.units .packageBody).first ≤ parsed.actionOuter.globals.position := by
  have cursor := unit_start_positions (reader := reader)
    (completion := PackageReaders.completion file length reader cells base) parsed.action_outer_started
  have units : parsed.specification.info.units = sources.units := by
    rw [← parsed.specified]
    exact Specification.readPackage_units reader (sources.prefix .packageSpecification) {units := sources.units}
  rw [units] at cursor
  exact Nat.le_of_lt cursor.1

theorem ParsedPackage.outer_routine_sources {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
      (sources.prefix .packageBody) parsed.actionOuter.globals parsed.actionOuter.info := by
  have domains := parsed.native_domains valid
  have native := unitReaders_entry_domain reader (PackageReaders.completion file length reader cells base)
    (specification_prefix_valid sources valid .packageBody) parsed.specification.exports domains.2.1
    parsed.specification.info domains.1 parsed.action_outer_started
  apply parsed.reached_routine_sources valid (parsed.outer_frame_source valid) native.frame native.metadata
    (parsed.outer_state_names valid) (start_declarations parsed.action_outer_started) _
    (parsed.action_outer_source valid).2.2.1 parsed.outer_first
  intro state member
  rw [(parsed.action_outer_source valid).1] at member
  rw [parsed.states]
  exact List.mem_append_left _ member

attribute [local irreducible] BodyFrame.readBodyWith

theorem ParsedPackage.suffix_entry_sources {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
      (sources.prefix .packageBody) parsed.history.before.globals parsed.history.before.info ∧
      (sources.units .packageBody).first ≤ parsed.history.before.globals.position := by
  have route := parsed.source_route
  dsimp only at route
  rcases route with ⟨_, ordinary⟩ | ⟨_, body, protectedBody⟩
  · rw [ordinary]
    exact ⟨parsed.outer_routine_sources valid, parsed.outer_first⟩
  · rw [protectedBody]
    refine ⟨after_protected_sources body
      (PackageReaders.completion_domain file length reader cells base (specification_prefix_valid sources valid .packageBody))
      (specification_prefix_valid sources valid .packageBody) (parsed.outer_routine_sources valid), ?_⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, advanced, restored⟩ := body.source
    rw [restored]
    exact Nat.le_trans parsed.outer_first (Nat.le_of_lt advanced)

/-- The accepted Current package derives all ordinary routine source frames
from its own header, protected footer, object rows and complete routine loop. -/
theorem ParsedPackage.suffix_sources {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) (valid : sources.Valid) :
    let suffix := parsed.sourceSuffix
    RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
      (sources.prefix .packageBody) suffix.routinesStart.globals suffix.routinesStart.info ∧
      ∀ row ∈ suffix.rows,
        RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
          (sources.prefix .packageBody) row.before.globals row.before.info ∧
        RoutineSources (sources.prefix .packageSpecification) parsed.specification.exports.scalarNames
          (sources.prefix .packageBody) row.result.globals row.result.info ∧
        (sources.units .packageBody).first ≤ row.before.globals.position := by
  let suffix := parsed.sourceSuffix
  have first := parsed.suffix_entry_sources valid
  have states := (PackageUnit.routine_prefix
    (base := PackageReaders.unitCalls file length reader cells base)
    (expression := MainPhysical.expression file)
    (calls := PackageReaders.completionCalls file length reader cells base) suffix.completions).states
  have bounds := state_bounds_from_final states.symm parsed.complete
  have objects := object_routine_sources suffix.declarations (fun _ _ => rfl)
    (PackageUnit.original_objects reader (PackageReaders.completion file length reader cells base)
      (specification_prefix_valid sources valid .packageBody)) first.1 bounds
  have routines := current_routine_sources
    (base := PackageReaders.unitCalls file length reader cells base)
    (expression := MainPhysical.expression file)
    (calls := PackageReaders.completionCalls file length reader cells base) suffix.completions
    (PackageReaders.completion_domain file length reader cells base (specification_prefix_valid sources valid .packageBody))
    objects (sources.units .packageBody).first (Nat.le_trans first.2 suffix.declarations.cursor_order.1)
  exact ⟨objects, routines.2⟩

end Silver.ApplicationAdmission.Current
