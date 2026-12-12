module

public import Silver.ProtectedActionLocalInvocation
public import Silver.ProtectedActionOutputInvocation
public import Silver.ScalarControlPackageStart

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionSource
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackageRoutineSources
open ApplicationPackageObjectRows
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative Initializers

/-- The shared initializer-source record consumes the result's public frame;
this view retains its actual package metadata and defining name. -/
def exportView (result : SpecificationResult) : SpecificationState :=
  ⟨result.info, result.exports, ⟨result.info.nameFirst, result.info.nameAfter⟩⟩

/-- Current source acceptance selects one local-declaration/output prelude.
Its checks and execution cover every private state and formal vector, without
requiring an ordinary-package source history or a valid caller input flag. -/
theorem invocation_start {file : OriginalFile} {length reader cells base globals info locals ready}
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
      file.prefixBytes ready.frame = true) :
    let h := packageHeader file.prefixBytes globals info
    let c := PackageBody.ordinaryCalls file length reader cells base
    let s := begun c file.prefixBytes locals
    let seeds := specified.seeds
    let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
      (routineInputs h.signature.info h.item) seeds
    let static := env.functions.bodies (initialState info.stateSchema)
    ∃ code : Initialization,
      code.Original file c h locals ready specText (exportView specResult) seeds env.functions info.stateSchema ∧
      Formed ctx first code.declarations ∧
      discharged (initializerChecks ctx first code.declarations ++ OutputPrefix.schemas s.frame 0 static code.outputs) = true ∧
      (∀ d ∈ code.declarations, d.PackageShape env.functions) ∧
      (∀ cell ∈ packageInitializerReads env.functions code.declarations, cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∀ row ∈ code.outputs, CheckedOutput file (PackageBody.context s) static row) ∧
      (∀ cell ∈ code.outputs.flatMap (outputReads file.prefixBytes.length h.signature.info env.functions),
        cell ∈ h.signature.info.effectCells ready.reads) ∧
      (∃ evaluated, OutputsAt file h.signature.info h.catalog static (formalIndices h.item) s code.outputs evaluated ∧
        Stored evaluated.frame ready.frame (chosen true h.signature.info (formalIndices h.item))) ∧
      ∀ captured, info.stateSchema.Fits captured → ∀ args,
        ArgumentsFit (h.item.signature h.signature.info).inputTypes args →
        ∃ state, code.enter file h s seeds env.functions captured args = some state ∧
          state.Fits (PackageBody.context ready)
            (layout file.prefixBytes.length h.signature.info (PackageBody.context ready)) info.stateSchema
            (initialFlow (PackageBody.context ready)) := by
  let h := packageHeader file.prefixBytes globals info
  let c := PackageBody.ordinaryCalls file length reader cells base
  let s := begun c file.prefixBytes locals
  have framed := packageHeader_frame size history.reader history.typed
  have metadata := readSignature_completion_typed size globals history.reader info history.typed
  have frames := header_local_frames size header framed started decls
  have entry := frames.output_entry (length := length) (reader := reader) (cells := cells) (base := base)
    metadata (header.states ▸ history.declarations) (header.states ▸ history.bounds)
  have final := frames.reached size metadata (header.states ▸ history.declarations)
    (header.states ▸ history.bounds) locked outputs checked
  obtain ⟨decls', _, sourceRows, formed, _, dischargedLocals, shapes, localReads, localCallees, localsRan⟩ :=
    local_invocation specified acceptedSpec specValid specTyped valid size history header prior noLocals
      schemaValid started room decls
  obtain ⟨known, stored, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room s
  obtain ⟨rows, evaluated, sequence, installed, checkedRows, carried, readRows,
      outputCallees, frameCallees, dischargedRows, evalRows⟩ :=
    output_invocation valid locked entry prior.valid stored known decls outputs
  let code : Initialization := ⟨decls', rows⟩
  have startAt : locals.frame.position ≤ s.frame.position :=
    Nat.le_of_lt (fixed_window (by decide) frames.begins).1
  have boundRows : LocalFrame h.signature.info.states (chosen true h.signature.info (formalIndices h.item)) s.frame :=
    frames.source.reposition startAt
  have before := boundRows.reposition sequence.preserves_context.2
  rw [← sequence.fields] at before
  have closed : ApplicationPackageRoutineClosedFrames.Closed evaluated.frame := by
    rw [sequence.fields]
    exact ⟨⟨entry.closed.dynamicFirst, entry.closed.names, entry.closed.arrayNames⟩, entry.closed.pure⟩
  have original : code.Original file c h locals ready specText (exportView specResult)
      specified.seeds env.functions info.stateSchema :=
    ⟨sourceRows, ⟨evaluated, sequence, installed⟩, boundRows, entry.valid.1,
      localCallees, outputCallees, frameCallees⟩
  refine ⟨code, original, formed, ?_, shapes, fun cell member => carried cell (localReads cell member),
    checkedRows, readRows, ⟨evaluated, sequence, installed⟩, ?_⟩
  · rw [discharged_append, dischargedLocals, dischargedRows]; rfl
  · intro captured fitting args allowed
    obtain ⟨_, stores, executed, _, preFit⟩ := localsRan captured args fitting allowed
    let pre := PackagePhysical.runtime captured stores
    have atInput : pre.Fits (PackageBody.context s) (layout file.prefixBytes.length h.signature.info (PackageBody.context s))
        info.stateSchema (initialFlow (PackageBody.context s)) := preFit
    obtain ⟨values, read, typed⟩ := evalRows pre atInput
    have installedFit := bindOutputs_fits before installed closed final.closed (s := pre)
      (by rwa [sequence.preserves_context.1]) typed
    refine ⟨_, ?_, installedFit⟩
    rw [original.enter_eq_frozen]
    exact Option.bind_eq_some_iff.mpr ⟨stores, executed, Option.bind_eq_some_iff.mpr ⟨values, read, rfl⟩⟩

end Silver.Packages.ProtectedObjects.ActionSource
