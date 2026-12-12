module

public import Silver.ScalarExpressionFunctionPackageChecked
public import Silver.ScalarExpressionFunctionPackageTables

@[expose] public section

namespace Silver.ApplicationPackageRoutineSources
open Compose Compose.Expressions Predicate Packages ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageFrameLayout ApplicationPackageObjectRows
open ScalarFunctions.ExpressionFunctions ScalarFunctions.Occurrence ApplicationPackageFormalStorage
open ApplicationPackageRoutineClosedFrames ApplicationPackageExportRows

private theorem finished_item_typed (h : PackageHeader) {after : Nat} {reads : ScalarReadEffects.ReadEffect}
    (typed : h.item.Typed) (bound : after ≤ maxSourceLength + 1)
    (width : reads.stateReads.length = PackageBindings.maxStates)
    (calleeWidth : reads.directCallees.length = PackageBindings.maxRoutines) :
    (h.finishedItem after reads).Typed := by
  rcases typed with ⟨sn, bn, sr, br, sf, sa, bf, _, ff, count, bounds, identity, _, _⟩
  have noWrites : PackageBindings.emptyStateSet.length = PackageBindings.maxStates := List.length_replicate
  exact ⟨sn, bn, sr, br, sf, sa, bf, bound, ff, count, bounds, identity, width, noWrites, calleeWidth⟩

private theorem expression_finish_typed {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    (valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed)
    (eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info)
    {body : CheckedBody} (bounded : body.after ≤ file.prefixBytes.length + 1) :
    let h := packageHeader file.prefixBytes globals info
    (h.finish globals body.after (h.bodyReads body)).info.Typed := by
  let h := packageHeader file.prefixBytes globals info
  have signed : h.signature.info.Typed := readSignature_completion_typed valid globals framed info typed
  have item : h.item.Typed := MetadataTypes.routine_at signed _
  have resultBound : body.after ≤ maxSourceLength + 1 := Nat.le_trans bounded (Nat.add_le_add_right valid.2 1)
  have width : (h.bodyReads body).stateReads.length = PackageBindings.maxStates := by
    simp only [PackageHeader.bodyReads, ReadEffects.complete, ScalarReadEffects.unionReads, PackageBindings.stateUnion,
      List.length_map, List.length_range]
  have calleeWidth : (h.bodyReads body).directCallees.length = PackageBindings.maxRoutines := by
    simp only [PackageHeader.bodyReads, ReadEffects.complete, ScalarReadEffects.unionReads, PackageBindings.unionCallees,
      List.length_map, List.length_range]
  have updated := finished_item_typed h item resultBound width calleeWidth
  have stored := MetadataTypes.set_routine signed (h.index - 1) _ updated
  rcases stored with ⟨name, bodyName, units, exports, states, routines, _, parameters, exportTypes, stateTypes,
    routineTypes, parameterTypes, protectedFields⟩
  have size : info.routines.length ≤ PackageBindings.maxRoutines := typed.2.2.2.2.2.1
  exact ⟨name, bodyName, units, exports, states, routines, Nat.le_trans eligible.1 size, parameters,
    exportTypes, stateTypes, routineTypes, parameterTypes, protectedFields⟩

/-- All persistent declaration facts survive an expression completion, as they
do for a block. The new body span and fixed-width masks are typed at this exit. -/
theorem expression_history_next {file : OriginalFile} {specText : Source} {constants : ScalarExpression.Environment}
    {globals : ParserState} {info : PackageBindings.Metadata} {prior : Prefix} {out : CompletionResult}
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (known : RoutineFrameFacts specText constants file.prefixBytes globals info) (started : file.first ≤ globals.position)
    (completed : readMatchedPackageCompletion file globals info prior valid known.framed known.typed = some out) :
    RoutineFrameFacts specText constants file.prefixBytes out.globals out.info := by
  let h := packageHeader file.prefixBytes globals info
  let readers := h.sourceReaders file prior valid (packageHeader_frame valid known.framed known.typed)
  have grammatical := h.sourceReaders_original prior original valid (packageHeader_frame valid known.framed known.typed)
  obtain ⟨body, start, close, parsed, spelling, returned, _⟩ :=
    readMatchedPackageCompletion_source original valid known.framed known.typed started completed
  have eligible := (readPackage_source (grammars := fun _ _ => readers) started grammatical parsed).1
  have progress := (readPackage_source (grammars := fun _ _ => readers) started grammatical parsed).2.1
  have bounded := spelling.extent.2.2
  subst out
  have facts := finish_package_fields eligible body.after (h.bodyReads body)
  let next := h.finish globals body.after (h.bodyReads body)
  have sameStates : next.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have retained := (readSignature_exec file.prefixBytes globals info true).retains_fields
  have sameExports : next.info.exports = info.exports := by
    simpa only [next, PackageHeader.finish, finishedInfo, h, packageHeader, SignatureStates.unchangedFields]
      using congrArg PackageBindings.Metadata.exports retained
  have tables := facts.2.2.2.2
  refine ⟨known.framed.at_position bounded, expression_finish_typed valid known.framed known.typed eligible bounded,
    ⟨known.tables.dynamicFirst, known.tables.names, known.tables.arrayNames⟩, ?_, ?_,
    Nat.lt_trans known.separated progress, ?_, ?_, ?_, known.declared.of_declarations tables.declared tables.routineDeclarations,
    known.interfaces.of_declarations tables.declared tables.routineDeclarations, ?_⟩
  · rw [sameStates]
    exact ⟨reframe known.initial.order rfl rfl (Nat.le_of_lt progress),
      fun state member => Nat.lt_trans (known.initial.statesBefore state member) progress, known.initial.scalarFields⟩
  · change GlobalScalarOrigins _ next.info.states globals.scalarNames
    rw [sameStates]
    exact known.origin
  · rw [sameStates]
    exact known.declarations
  · rw [sameStates]
    exact known.clear
  · rw [sameStates]
    exact known.bounds
  · rw [sameExports]
    exact fun item member => Nat.lt_trans (known.exports item member) progress

private theorem function_effects_covered (h : PackageHeader) (file : OriginalFile) (prior : Prefix)
    (body : CheckedBody) (inputs : List InputBinding) (seeds : List LocalInitializer) :
    (h.function file prior body inputs seeds).effects.CoveredBy h.signature.info.stateSchema := by
  apply PackageFunction.source_effects_covered (info := h.signature.info)
    (f := h.function file prior body inputs seeds) (routine := h.finishedItem body.after (h.bodyReads body))
  simp only [PackageHeader.function, PackageHeader.finishedItem, PackageBindings.Routine.effects]

/-- Install one original expression declaration in the private callable prefix
and the ordinary shared library. All views use the same returned body and its
specification constants, including when nobody calls the declaration. -/
theorem matched_package_entry_read {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source} {specStart specEnd : SpecificationState}
    {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {prior : Prefix} (safe : prior.Valid info.stateSchema)
    (count : prior.routines.length = info.completed) (stored : prior.StoredReads info) (slots : prior.PackageSlots info)
    {library : RoutineLibrary} (members : library.effects = ApplicationPackageCalls.completedEnvironment info)
    (typedLibrary : library.environment.Typed info.stateSchema) (localLibrary : library.environment.LocalOn library.effects)
    (started : file.first ≤ globals.position) {out : CompletionResult}
    (completed : readMatchedPackageCompletion file globals info prior valid history.framed history.typed = some out) :
    let h := packageHeader file.prefixBytes globals info
    let readers := h.sourceReaders file prior valid (packageHeader_frame valid history.framed history.typed)
    ∃ body start close, readPackage file (fun _ _ => readers) globals info prior = some body ∧
      BodyAt readers (callerAt h.context) h.frame.position body start close ∧
      out = h.finish globals body.after (h.bodyReads body) ∧
      (∀ check ∈ body.result.checks (callerAt h.context) (prior.bodies (initialState h.signature.info.stateSchema))
        (initialFlow h.context) h.item.resultDomain, check.InFragment) ∧
      let routine := h.function file prior body (routineInputs h.signature.info h.item)
        ((specificationSeeds specRows).map ConstantSeed.initializer)
      let next := prior.appendRoutine (some routine)
      let ordinary := routine.extend info.stateSchema library
      routine.signature.Valid ∧ next.Valid out.info.stateSchema ∧ next.routines.length = out.info.completed ∧
      next.StoredReads out.info ∧ next.PackageSlots out.info ∧
      ordinary.effects = ApplicationPackageCalls.completedEnvironment out.info ∧
      ordinary.environment.Typed out.info.stateSchema ∧ ordinary.environment.LocalOn ordinary.effects ∧
      (∀ frame, next.bodies frame (.packageFunction out.info.completed) = some (routine.atFrame frame)) ∧
      ∀ frame, info.stateSchema.Fits frame → ∀ values, ScalarFunctions.ArgumentsFit routine.signature.formals values →
        let result := ordinary.environment.functions (library.environment.signatures.length + 1) frame values
        routine.run frame values = some result ∧ routine.signature.result.Contains result := by
  let h := packageHeader file.prefixBytes globals info
  let entered := packageHeader_frame valid history.framed history.typed
  let readers := h.sourceReaders file prior valid entered
  let grammars := fun (_ : ParseContext) (_ : ScalarFunctions.Visibility.Catalog) => readers
  let inputs := routineInputs h.signature.info h.item
  let seeds := (specificationSeeds specRows).map ConstantSeed.initializer
  have grammatical := h.sourceReaders_original prior original valid entered
  have shaped (closed : ClosedFunctionContext h.context) := h.sourceReaders_shape prior valid entered closed
  obtain ⟨body, start, close, parsed, spelling, result, checks⟩ :=
    readMatchedPackageCompletion_source original valid history.framed history.typed started completed
  obtain ⟨same, accepted, signature, safeNext, countNext, storedNext, lookup⟩ :=
    expression_prefix_step (grammars := grammars) specified specValid specFrame specOrder specEmpty history
      schemaValid safe count stored started grammatical shaped completed
  have equal := Option.some.inj (accepted.symm.trans parsed)
  subst same
  obtain ⟨slot, parsedSlot, slotsNext, effects⟩ := readPackageCompletion_tables (grammars := grammars)
    started grammatical count slots completed library members inputs seeds
  have equal := Option.some.inj (parsedSlot.symm.trans parsed)
  subst slot
  let routine := h.function file prior body inputs seeds
  have states : out.info.states = info.states := result ▸ readSignature_states file.prefixBytes globals info true
  have schema : out.info.stateSchema = info.stateSchema := state_schema_equal states
  have current : some routine ∈ (prior.appendRoutine (some routine)).routines := by simp [Prefix.appendRoutine]
  have sound := safeNext.packageBodies routine current
  have locality := safeNext.packageLocalOn routine current
  rw [schema] at sound locality
  have covered : routine.effects.CoveredBy info.stateSchema := by
    have headerSchema : h.signature.info.stateSchema = info.stateSchema :=
      state_schema_equal (readSignature_states file.prefixBytes globals info true)
    rw [← headerSchema]
    exact function_effects_covered h file prior body inputs seeds
  refine ⟨body, start, close, parsed, spelling, result, checks, signature, safeNext, countNext, storedNext, slotsNext,
    effects, ?_, routine.extend_localOn info.stateSchema localLibrary, lookup, ?_⟩
  · rw [schema]
    exact PackageFunction.extend_typed typedLibrary schemaValid covered locality sound
  · intro frame fit values permitted
    exact PackageFunction.extend_reached library schemaValid covered locality sound fit permitted

/-- The callable and effect projections of the original matched entry. -/
theorem matched_package_entry {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source} {specStart specEnd : SpecificationState}
    {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {prior : Prefix} (safe : prior.Valid info.stateSchema)
    (count : prior.routines.length = info.completed) (stored : prior.StoredReads info) (slots : prior.PackageSlots info)
    {library : RoutineLibrary} (members : library.effects = ApplicationPackageCalls.completedEnvironment info)
    (typedLibrary : library.environment.Typed info.stateSchema) (localLibrary : library.environment.LocalOn library.effects)
    (started : file.first ≤ globals.position) {out : CompletionResult}
    (completed : readMatchedPackageCompletion file globals info prior valid history.framed history.typed = some out) :
    let h := packageHeader file.prefixBytes globals info
    let readers := h.sourceReaders file prior valid (packageHeader_frame valid history.framed history.typed)
    ∃ body start close, BodyAt readers (callerAt h.context) h.frame.position body start close ∧
      out = h.finish globals body.after (h.bodyReads body) ∧
      (∀ check ∈ body.result.checks (callerAt h.context) (prior.bodies (initialState h.signature.info.stateSchema))
        (initialFlow h.context) h.item.resultDomain, check.InFragment) ∧
      let routine := h.function file prior body (routineInputs h.signature.info h.item)
        ((specificationSeeds specRows).map ConstantSeed.initializer)
      let next := prior.appendRoutine (some routine)
      let ordinary := routine.extend info.stateSchema library
      routine.signature.Valid ∧ next.Valid out.info.stateSchema ∧ next.routines.length = out.info.completed ∧
      next.StoredReads out.info ∧ next.PackageSlots out.info ∧
      ordinary.effects = ApplicationPackageCalls.completedEnvironment out.info ∧
      ordinary.environment.Typed out.info.stateSchema ∧ ordinary.environment.LocalOn ordinary.effects ∧
      (∀ frame, next.bodies frame (.packageFunction out.info.completed) = some (routine.atFrame frame)) ∧
      ∀ frame, info.stateSchema.Fits frame → ∀ values, ScalarFunctions.ArgumentsFit routine.signature.formals values →
        let result := ordinary.environment.functions (library.environment.signatures.length + 1) frame values
        routine.run frame values = some result ∧ routine.signature.result.Contains result := by
  obtain ⟨body, start, close, _, facts⟩ :=
    matched_package_entry_read specified specValid specFrame specOrder specEmpty original valid history
      schemaValid safe count stored slots members typedLibrary localLibrary started completed
  exact ⟨body, start, close, facts⟩

end Silver.ApplicationPackageRoutineSources
