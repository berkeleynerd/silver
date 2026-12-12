module

public import Silver.ProtectedOrdinaryPrelude
public import Silver.ProtectedOrdinaryResultRows
public import Silver.ProtectedOrdinaryRoutine
public import Silver.ProtectedActionRoutineSource

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackageRoutineSources ApplicationPackageSourceEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers EffectSummaries ActionSource

/-- The actual Current ordinary completion constructs its source-order
initializer, full block and return. No earlier fallback scanner or completed
callable semantics are substituted for the selected current source. -/
theorem ordinary_code {file : OriginalFile} {length reader cells base globals info locals ready returned result}
    {specText : Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (physical : ConditionNative.Reached.PhysicalLibrary) (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (header : HeaderSource file.prefixBytes globals info)
    {env : Statements.Environment} (prior : PrefixFacts info env.functions env.library)
    (noLocals : env.functions.locals = []) (schemaValid : info.stateSchema.Valid)
    (started : file.first ≤ globals.position) (room : info.completed < info.routines.length)
    (outside : (packageHeader file.prefixBytes globals info).inAction = false)
    (writes : CompletedFunctionWrites (packageHeader file.prefixBytes globals info).signature.info)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
        file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info
      let calls := PackageReaders.completionCalls file length reader cells base
      Completion.installOutputs calls file.prefixBytes h h.catalog
        (begun calls.ordinary file.prefixBytes locals) = some ready)
    (checked : (PackageReaders.completionCalls file length reader cells base).ordinary.primitives.validState
      file.prefixBytes ready.frame = true)
    (ret : let h := packageHeader file.prefixBytes globals info
      let calls := PackageReaders.completionCalls file length reader cells base
      Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h ready)
        (Completion.bodyScan calls file.prefixBytes h ready) = some returned)
    (ending : Completion.checkedEnding (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes globals (packageHeader file.prefixBytes globals info) returned = some result) :
    let h := packageHeader file.prefixBytes globals info
    let c := PackageBody.ordinaryCalls file length reader cells base
    let s := begun c file.prefixBytes locals
    let seeds := specified.seeds
    let effects := maskEffects h.signature.info result.value.reads result.value.writes
    let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
      (routineInputs h.signature.info h.item) seeds
    ∃ code : RoutineCode,
      PreludeSource code.init file c h locals ready specText (exportView specResult) seeds env.functions info.stateSchema ∧
      FullRoutineSource physical.toPhysicalWorkers code file h s ready seeds env info.stateSchema returned result.value effects ∧
      Formed ctx first code.init.declarations ∧
      discharged (initializerChecks ctx first code.init.declarations ++
        OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) code.init.outputs) = true := by
  let h := packageHeader file.prefixBytes globals info
  let c := PackageBody.ordinaryCalls file length reader cells base
  let calls := PackageReaders.completionCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  let scan := scanned file h ready
  let effects := maskEffects h.signature.info result.value.reads result.value.writes
  let static := env.functions.bodies (initialState info.stateSchema)
  obtain ⟨init, prelude, formed, dischargedInit, declarationShapes, initReads,
      outputRows, outputReads, contexts, start⟩ :=
    OrdinarySource.invocation_start specified acceptedSpec specValid specTyped valid size history header prior noLocals
      schemaValid started room decls outputs checked
  have framed := packageHeader_frame size history.reader history.typed
  have metadata := readSignature_completion_typed size globals history.reader info history.typed
  have frames := header_local_frames size header framed started decls
  have frame := reached_frame frames size metadata (header.states ▸ history.declarations)
    (header.states ▸ history.bounds) outputs checked
  have schema : h.signature.info.stateSchema = info.stateSchema := state_schema_equal header.states
  obtain ⟨same, stored, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room ready
  obtain ⟨present, kept⟩ := Completion.ending_includes metadata.2.2.2.2.1 ret ending
  have scanEqual := current_scan (length := length) (reader := reader) (cells := cells) (base := base) (state := ready) outside
  rw [scanEqual] at present kept
  obtain ⟨⟨block, original⟩, _, _⟩ := block_at (env := env) physical valid size prior noLocals room framed frame writes present
  have incoming := original.incoming.trans kept
  have captured : ∀ cell ∈ h.signature.info.effectCells ready.reads, cell ∈ effects.cells :=
    fun cell member => List.mem_append_left _ (incoming.reads cell member)
  have terminal : ∃ value, FullTerminalAt file h ready static env scan result.value value ∧
      ∀ v, value = some v → ∀ cell ∈ resultCells file h ready env.functions v, cell ∈ effects.cells := by
    cases kind : h.item.kind with
    | function =>
      have currentRet := ret
      dsimp only at currentRet
      rw [scanEqual] at currentRet
      obtain ⟨value, source⟩ := function_result outside kind same stored metadata.2.2.2.2.1 currentRet ending
      exact ⟨some value, .function kind source, fun _ equal cell member => by
        cases equal
        exact List.mem_append_left _ (source.reads cell member)⟩
    | procedure =>
      obtain ⟨names, actuals, rows⟩ := result_rows size history header decls outputs
      exact ⟨none, .procedure kind rows names, fun _ impossible => nomatch impossible⟩
  obtain ⟨value, terminal, reads⟩ := terminal
  let code : RoutineCode := ⟨init, block, value⟩
  refine ⟨code, prelude, ⟨original, terminal, ?_, original.covered.trans kept,
    reads, frame.closed.arrayNames, frame.closed.names, ?_, start, ?_⟩, formed, dischargedInit⟩
  · intro kind
    exact (Completion.checkedReturn_procedure kind ret).trans scanEqual
  · rw [← schema]
    exact prelude.layout frame
  · intro left right args first second lf rf same enteredLeft enteredRight
    exact prelude.agrees prior.valid declarationShapes (fun cell member => captured cell (initReads cell member))
      outputRows contexts (fun cell member => captured cell (outputReads cell member))
      lf rf same enteredLeft enteredRight

end Silver.Packages.ProtectedObjects.OrdinarySource
