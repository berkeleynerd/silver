module

public import Silver.ProtectedActionLocalInvocation
public import Silver.ScalarExpressionFunctionPackageChecked

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate Packages ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageFrameLayout ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.ExpressionFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Initializers ApplicationPackageFormalStorage ApplicationPackageRoutineClosedFrames

/-- The current specification and reached frame select one expression body.
Its full-domain safety uses only the actual declaration and initializer
histories, including protected components hidden from the visible frame. -/
theorem original_expression_function {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {prior : ScalarFunctions.ExpressionFunctions.Prefix}
    (safe : prior.Valid info.stateSchema) (started : file.first ≤ globals.position)
    {grammars : ParseContext → ScalarFunctions.Visibility.Catalog → ScalarFunctions.ExpressionFunctions.Readers file.prefixBytes}
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    {body : CheckedBody} (read : readPackage file grammars globals info prior = some body) :
    let h := packageHeader file.prefixBytes globals info
    let function := h.function file prior body (routineInputs h.signature.info h.item)
      (specified.seeds.map ConstantSeed.initializer)
    function.signature.Valid ∧ ∀ frame, info.stateSchema.Fits frame → ∀ allowed, (function.atFrame frame).Sound allowed := by
  let h := packageHeader file.prefixBytes globals info
  have eligible : h.Eligible file.prefixBytes info := (readPackage_source started grammatical read).1
  have present : h.frame.position ≠ 0 := eligible.2.2.2.1
  have kind : h.item.kind = .function := eligible.2.2.2.2.1
  obtain ⟨order, window, cursor, sameStates⟩ := packageHeader_source eligible
  have schema : h.signature.info.stateSchema = info.stateSchema := state_schema_equal sameStates
  let inputs := routineInputs h.signature.info h.item
  let initial : SharedRanges := ⟨h.signature.info.stateSchema.integerRanges, inputRangesFrom Integer.emptyRanges inputs⟩
  let seeds := specified.seeds
  let seeded := seedRanges initial seeds
  have entered : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have closed : Closed h.frame := routineFrame_closed (calls := routineFrameReaders) rfl rfl history.frame.tables present
  obtain ⟨sourceRows, bounded⟩ := PackageSeed.Current.source_rows (.package specified) acceptedSpec
    (calls := routineFrameReaders) rfl rfl rfl (sameStates ▸ history.frame.source) (sameStates ▸ history.frame.origins)
    window history.separated order.bounded entered present
  have declaredRows := sourceRows.body_ready (routine_frame_ready (calls := routineFrameReaders) rfl rfl rfl entered present)
  have declared : h.context.analysis.declared = seeded.view (h.layout file) :=
    body_declared_view declaredRows bounded closed.arrayNames
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have interfaces := history.interfaces.of_declarations tables.declared tables.routineDeclarations
  have modes : DeclaredFormalModes h.signature.info := readSignature_formal_modes file.prefixBytes globals info true history.declared
  have within : info.completed < h.signature.info.routines.length := by rw [tables.lengths.2]; exact eligible.1
  have member : h.item ∈ h.signature.info.routines := by
    change h.signature.info.routineAt (info.completed + 1) ∈ h.signature.info.routines
    simp only [PackageBindings.Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within, Option.getD_some]
    exact List.getElem_mem within
  have inputTypes : inputs.map InputBinding.domain = h.valueSignature.formals := by
    simpa only [PackageBindings.Routine.signature, kind, RoutineSignature.inputTypes, PackageHeader.valueSignature]
      using routineInputs_interface modes member
  have shape : h.context.names.shape = Bindings.emptyShape := by
    change h.frame.names.shape = Bindings.emptyShape
    rw [closed.names, empty_names_shape]
  have noArguments : h.context.hasArguments = false := by
    change decide (h.frame.dynamicFirst ≠ 0) = false
    rw [closed.dynamicFirst]
    decide
  have begins : initialFlow h.context = ⟨ScalarFunctions.entryContext, seeded.view (h.layout file)⟩ := by
    rw [initialFlow_declared h.context noArguments rfl, declared]
  have validSig : h.valueSignature.Valid := by
    simpa only [PackageBindings.Routine.signature, kind, RoutineSignature.Valid, PackageHeader.valueSignature]
      using interfaces.routines _ member
  constructor
  · exact validSig
  · intro frame fit allowed
    exact packageFunction_sound started grammatical read (schema ▸ safe) (schema ▸ schemaValid)
      (interfaces.routine_inputs modes member) inputTypes
      (constant_seeds_check seeds initial (specified.seeds_valid specValid specTyped)) (constant_seeds_readable seeds)
      shape begins (schema ▸ fit) allowed


theorem original_expression_local {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (_acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {prior : ScalarFunctions.ExpressionFunctions.Prefix}
    (safe : prior.Valid info.stateSchema) (count : prior.routines.length = info.completed) (stored : prior.StoredReads info)
    (started : file.first ≤ globals.position)
    {grammars : ParseContext → ScalarFunctions.Visibility.Catalog → ScalarFunctions.ExpressionFunctions.Readers file.prefixBytes}
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (grammarShape : let h := packageHeader file.prefixBytes globals info
      ClosedFunctionContext h.context → PackageShape.ReadersShape (grammars h.context h.catalog))
    {body : CheckedBody} (read : readPackage file grammars globals info prior = some body) :
    let h := packageHeader file.prefixBytes globals info
    let function := h.function file prior body (routineInputs h.signature.info h.item)
      (specified.seeds.map ConstantSeed.initializer)
    function.LocalOn info.stateSchema := by
  let h := packageHeader file.prefixBytes globals info
  obtain ⟨eligible, _, _, _, spelling, _, _, _⟩ := readPackage_source started grammatical read
  obtain ⟨_, _, _, states⟩ := packageHeader_source eligible
  have schema : h.signature.info.stateSchema = info.stateSchema := state_schema_equal states
  have tables : CompletedTables info h.signature.info := readSignature_tables file.prefixBytes globals info
  have modes : DeclaredFormalModes h.signature.info := readSignature_formal_modes file.prefixBytes globals info true history.declared
  have interfaces := history.interfaces.of_declarations tables.declared tables.routineDeclarations
  have within : info.completed < h.signature.info.routines.length := by rw [tables.lengths.2]; exact eligible.1
  have member : h.item ∈ h.signature.info.routines := by
    change h.signature.info.routineAt (info.completed + 1) ∈ h.signature.info.routines
    simp only [PackageBindings.Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem within, Option.getD_some]
    exact List.getElem_mem within
  have kind : h.item.kind = .function := eligible.2.2.2.2.1
  have domains : (routineInputs h.signature.info h.item).map InputBinding.domain = h.valueSignature.formals := by
    simpa only [PackageBindings.Routine.signature, kind, RoutineSignature.inputTypes,
      PackageHeader.valueSignature] using routineInputs_interface modes member
  have room : h.signature.info.states.length ≤ PackageBindings.maxStates := by
    rw [states]
    exact history.typed.2.2.2.2.1
  have shaped := PackageShape.result_shape (grammarShape (packageHeader_closed history.frame.tables eligible)) spelling.operand
  rw [← schema]
  exact packageFunction_local (schema ▸ safe) room (stored.transfer count states tables) (schema ▸ schemaValid)
    (interfaces.routine_inputs modes member) domains (specified.seeds_valid specValid specTyped) shaped


end Silver.Packages.ProtectedObjects.OrdinarySource
