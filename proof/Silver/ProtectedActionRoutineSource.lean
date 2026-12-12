module

public import Silver.ProtectedActionPreludeSource
public import Silver.ProtectedActionResultRows
public import Silver.ProtectedActionRoutine
public import Silver.ProtectedCompletionTables

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ApplicationPackageSourceEffects EffectSummaries

/-- Resetting an action's runtime summary leaves the return/body masks
unchanged. Every incoming and executable block access reaches the footer. -/
theorem ending_includes {calls : Calls} {text globals h ctx scanned returned result}
    (capacity : h.signature.info.states.length ≤ maxStates)
    (read : checkedReturn calls text h ctx scanned = some returned)
    (ending : checkedEnding calls text globals h returned = some result) :
    scanned.scan.position ≠ 0 ∧
      Included (scanEffects h.signature.info scanned)
        (maskEffects h.signature.info result.value.reads result.value.writes) := by
  obtain ⟨value, closed, saved⟩ := Option.map_eq_some_iff.mp ending
  cases saved
  exact ControlNative.PackageBody.ending_includes (arm := value) capacity read closed

theorem installed_effects {globals : ParserState} (h : PackageHeader) (result : Result)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := result.install h globals
    (out.info.routineAt out.info.completed).effects out.info =
      maskEffects h.signature.info result.value.reads result.value.writes := by
  dsimp only
  rw [result.installed_routine h globals room]
  rfl

end Silver.Packages.ProtectedObjects.Completion

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackageRoutineSources ApplicationPackageSourceEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers EffectSummaries

/-- Actual Current completion acceptance constructs the action's single
initializer, block and result, together with the complete runtime source
contract. All native stages use the original disabled action context. -/
theorem action_code {file : OriginalFile} {length reader cells base globals info locals ready returned result}
    {specText : Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (header : HeaderSource file.prefixBytes globals info)
    {env : Statements.Environment} (prior : PrefixFacts info env.functions env.library)
    (noLocals : env.functions.locals = []) (schemaValid : info.stateSchema.Valid)
    (started : file.first ≤ globals.position) (room : info.completed < info.routines.length)
    (locked : (packageHeader file.prefixBytes globals info).inAction = true)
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
    let calls := PackageReaders.completionCalls file length reader cells base
    let s := begun c file.prefixBytes locals
    let seeds := specified.seeds
    let effects := maskEffects h.signature.info result.value.reads result.value.writes
    let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
      (routineInputs h.signature.info h.item) seeds
    ∃ code : RoutineCode,
      code.init.Original file c h locals ready specText (exportView specResult) seeds env.functions info.stateSchema ∧
      ActionRuntime.Source code file calls h s ready seeds env info.stateSchema
        (Completion.bodyScan calls file.prefixBytes h ready) result.value effects ∧
      Formed ctx first code.init.declarations ∧
      discharged (initializerChecks ctx first code.init.declarations ++
        OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) code.init.outputs) = true := by
  let h := packageHeader file.prefixBytes globals info
  let c := PackageBody.ordinaryCalls file length reader cells base
  let calls := PackageReaders.completionCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  let scan := Completion.bodyScan calls file.prefixBytes h ready
  let effects := maskEffects h.signature.info result.value.reads result.value.writes
  let static := env.functions.bodies (initialState info.stateSchema)
  obtain ⟨init, prelude, formed, dischargedInit, declarationShapes, initReads,
      outputRows, outputReads, ⟨_, sequence, _⟩, start⟩ :=
    ActionSource.invocation_start specified acceptedSpec specValid specTyped valid size history header prior noLocals
      schemaValid started room locked decls outputs checked
  have framed := packageHeader_frame size history.reader history.typed
  have metadata := readSignature_completion_typed size globals history.reader info history.typed
  have frames := header_local_frames size header framed started decls
  have frame := frames.reached size metadata (header.states ▸ history.declarations)
    (header.states ▸ history.bounds) locked outputs checked
  have schema : h.signature.info.stateSchema = info.stateSchema := state_schema_equal header.states
  obtain ⟨same, stored, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room ready
  obtain ⟨present, kept⟩ := Completion.ending_includes metadata.2.2.2.2.1 ret ending
  obtain ⟨⟨block, original⟩, _, _⟩ := package_block_at (env := env) frame valid locked same stored present
  have incoming := original.incoming.trans kept
  have captured : ∀ cell ∈ h.signature.info.effectCells ready.reads, cell ∈ effects.cells :=
    fun cell member => List.mem_append_left _ (incoming.reads cell member)
  have terminal : ∃ value, TerminalAt file h ready static env scan block result.value value ∧
      ∀ v, value = some v → ∀ cell ∈ resultCells file h ready env.functions v, cell ∈ effects.cells := by
    cases kind : h.item.kind with
    | function =>
      obtain ⟨value, source, _⟩ := ActionReturns.function_result original kind frame.closed_context same stored
        metadata.2.2.2.2.1 ret ending
      exact ⟨some value, .function kind source, fun _ equal cell member => by
        cases equal
        exact List.mem_append_left _ (source.reads cell member)⟩
    | procedure =>
      obtain ⟨names, actuals, rows⟩ := result_rows size history header locked decls outputs
      exact ⟨none, .procedure kind rows names, fun _ impossible => nomatch impossible⟩
  obtain ⟨value, terminal, reads⟩ := terminal
  let code : RoutineCode := ⟨init, block, value⟩
  refine ⟨code, prelude, ⟨original, terminal, rfl, rfl, original.covered.trans kept,
    reads, frame.closed.arrayNames, ?_, ?_, ?_⟩, formed, dischargedInit⟩
  · rw [current_context calls h ready locked rfl, ← schema]
    exact frames.layout frame locked outputs
  · rw [current_context calls h ready locked rfl, current_input calls h ready locked rfl, initial_flow]
    exact start
  · intro left right args first second lf rf same enteredLeft enteredRight
    exact Initialization.agrees prelude prior.valid declarationShapes (fun cell member => captured cell (initReads cell member))
      outputRows sequence.row_context (fun cell member => captured cell (outputReads cell member))
      lf rf same enteredLeft enteredRight

end Silver.Packages.ProtectedObjects.ActionSource
