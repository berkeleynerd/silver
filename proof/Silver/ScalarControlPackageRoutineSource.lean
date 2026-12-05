module

public import Silver.ScalarControlPackageRoutine

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageObjectRows
open ApplicationPackageRoutineSources ApplicationPackageSourceEffects ExpressionFunctions ExpressionFunctions.PackageNative Initializers ControlBlocks

/-- Acceptance of the actual ordinary arm supplies one executable routine,
its source block and ending, all prelude checks, and a fitting invocation
for each declared private state and formal vector. -/
theorem ordinary_code {file : OriginalFile} {length reader cells base globals info locals ready returned arm}
    {specText : Source} {specStart specEnd : SpecificationState} {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    {env : Statements.Environment} (prior : PrefixFacts info env.functions env.library) (noLocals : env.functions.locals = [])
    (schemaValid : info.stateSchema.Valid) (started : file.first ≤ globals.position)
    (room : info.completed < info.routines.length)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (decls : let h := packageHeader file.prefixBytes globals info
      enteredLocals (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputs : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready)
    (checked : (ordinaryCalls file length reader cells base).primitives.validState file.prefixBytes ready.frame = true)
    (ret : let h := packageHeader file.prefixBytes globals info; let c := ordinaryCalls file length reader cells base
      checkedReturn c file.prefixBytes h.catalog h (completionContextOf c.primitives ready (decide (h.item.kind = .procedure))) (bodyScan c file.prefixBytes h h.catalog ready) = some returned)
    (ending : checkedEnding (ordinaryCalls file length reader cells base) file.prefixBytes globals
      (packageHeader file.prefixBytes globals info) returned = some arm) :
    let h := packageHeader file.prefixBytes globals info
    let s := begun (ordinaryCalls file length reader cells base) file.prefixBytes locals
    let out := arm.install h globals
    let effects := (out.info.routineAt out.info.completed).effects out.info
    let seeds := specificationSeeds specRows
    let ctx := PackageSeed.context h.signature.info specText.length specEnd.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame (routineInputs h.signature.info h.item) seeds
    ∃ code : RoutineCode,
      code.init.Original file (ordinaryCalls file length reader cells base) h locals ready specText specEnd seeds env.functions info.stateSchema ∧
      code.Source file h s ready seeds env info.stateSchema returned arm effects ∧
      Formed ctx first code.init.declarations ∧
      discharged (initializerChecks ctx first code.init.declarations ++
        OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) code.init.outputs) = true := by
  let h := packageHeader file.prefixBytes globals info
  let s := begun (ordinaryCalls file length reader cells base) file.prefixBytes locals
  let seeds := specificationSeeds specRows
  let out := arm.install h globals
  let effects := (out.info.routineAt out.info.completed).effects out.info
  let static := env.functions.bodies (initialState info.stateSchema)
  obtain ⟨init, prelude, formed, dischargedInit, declarationShapes, initReads, outputRows, outputReads, ⟨_, sequence, _⟩, start⟩ :=
    invocation_start specified specValid specFrame specOrder specEmpty valid size history prior noLocals schemaValid started room
      signed present decls outputs checked
  have frame := reached_frame size history started signed present decls outputs checked
  have fit := invocation_layout size history started signed present decls outputs checked
  obtain ⟨block, original, footprint, entered, returnedValue⟩ :=
    ordinary_block reader base valid prior noLocals room frame ret ending
  have captured : ∀ cell ∈ h.signature.info.effectCells ready.reads, cell ∈ effects.cells :=
    fun cell member => List.mem_append_left _ (entered.reads cell member)
  have terminal : ∃ value, TerminalAt file h ready static env (scanned file h ready) block arm value ∧
      ∀ v, value = some v → ∀ cell ∈ resultCells file h ready env.functions v, cell ∈ effects.cells := by
    cases kind : h.item.kind with
    | function =>
      obtain ⟨v, source, reads⟩ := returnedValue kind
      exact ⟨some v, .function kind source, fun _ eqn cell member => by
        cases eqn
        exact List.mem_append_left _ (reads cell member)⟩
    | procedure =>
      obtain ⟨names, actuals, rows⟩ := procedure_result_rows size history signed present decls outputs
      exact ⟨none, .procedure kind rows names, fun _ eqn => by cases eqn⟩
  obtain ⟨value, result, reads⟩ := terminal
  let code : RoutineCode := ⟨init, block, value⟩
  have scan : h.item.kind = .procedure → returned = scanned file h ready :=
    fun kind => checkedReturn_procedure kind ret
  refine ⟨code, prelude, ⟨original, result, scan, footprint, reads, frame.closed.arrayNames, frame.closed.names,
    fit, start, ?_⟩, formed, dischargedInit⟩
  intro left right args l r lf rf same enteredLeft enteredRight
  exact Initialization.agrees prelude prior.valid declarationShapes (fun c m => captured c (initReads c m)) outputRows
    sequence.row_context (fun c m => captured c (outputReads c m)) lf rf same enteredLeft enteredRight

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
