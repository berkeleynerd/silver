module

public import Silver.ScalarExpressionFunctionPackageReaders
public import Silver.ScalarExpressionFunctionPackage
public import Silver.ScalarCallReachedDepth
public import Silver.ScalarCallSourceObligations
public import Silver.ApplicationPackageDeclarationsSignatureCursor
public import Silver.ApplicationPackageDeclarationsSignatureMetadataTypes
public import Silver.ApplicationPackageRoutineFrameContract
public import Silver.ApplicationPackageRoutineClosedFrames

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed Packages Initializers
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineClosedFrames

/-- The matching signature updates the declaration metadata before the native
routine frame is installed, including the frame of a zero-formal function. -/
theorem packageHeader_frame {text : Source} {globals : ParserState} {info : PackageBindings.Metadata}
    (valid : ValidText text) (framed : ReaderFrame text globals) (typed : info.Typed) :
    ReaderFrame text (packageHeader text globals info).frame :=
  ApplicationPackageRoutineFrame.routine_frame_reader globals framed _
    (ApplicationPackageRoutineFrame.parameterBounds_of_typed
      (readSignature_completion_typed valid globals framed info typed)) _ _
    (readSignature_header_cursor text globals info true)

theorem packageHeader_closed {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    (tables : Tables globals) (eligible : (packageHeader file.prefixBytes globals info).Eligible file.prefixBytes info) :
    ClosedFunctionContext (packageHeader file.prefixBytes globals info).context := by
  let h := packageHeader file.prefixBytes globals info
  have closed : Closed h.frame := routineFrame_closed (calls := routineFrameReaders) rfl rfl tables eligible.2.2.2.1
  apply ClosedFunctionContext.ofEmpty closed.pure _ closed.names closed.arrayNames
  change decide (h.frame.dynamicFirst ≠ 0) = false
  rw [closed.dynamicFirst]
  decide

/-- Actual Function_Result_At reads the completed package prefix with the
matched catalogue, Ordinary_Input and empty array initials at Initial_Flow. -/
noncomputable def PackageHeader.sourceReaders (h : PackageHeader) (file : OriginalFile) (prior : Prefix)
    (_valid : ValidText file.prefixBytes) (_framed : ReaderFrame file.prefixBytes h.frame) : Readers file.prefixBytes :=
  let ctx := h.context
  let bodies := prior.bodies (initialState h.signature.info.stateSchema)
  let lengths := initializerLengths file.prefixBytes ctx
  let joined := reachedSource file ctx h.catalog {} (fun f => ctx.flow f) bodies lengths
  PackageShape.reachedDeclaration joined .allElements (ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments))

theorem PackageHeader.sourceReaders_valid (h : PackageHeader) {file : OriginalFile} (prior : Prefix)
    (original : file.Valid) (_valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes h.frame) :
    let ctx := h.context
    let bodies := prior.bodies (initialState h.signature.info.stateSchema)
    let lengths := initializerLengths file.prefixBytes ctx
    (reachedSource file ctx h.catalog {} ctx.flow bodies lengths).Valid ctx ctx.flow bodies := by
  let ctx := h.context
  have full := framed.native.ready.baseReady framed.typed.scalarCount
  have ready : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating := by
    refine ⟨fun _ => full.body, Nat.zero_le _, ?_, full.mutable_bounds, full.size⟩
    intro index positive inside
    change index ≤ 0 at inside
    omega
  let model := fun f : ActiveFlow => ctx.flow f
  let lengths := initializerLengths file.prefixBytes ctx
  let bodies := prior.bodies (initialState h.signature.info.stateSchema)
  have lengthsValid : lengths.Valid ctx model bodies := by
    have same : (fun facts => ArrayBindings.InitializerCells.flow ctx facts (ArrayBindings.InitializerCells.ofList [])) = model := by
      funext facts
      exact ArrayBindings.InitializerCells.flow_singletons ctx facts []
    rw [← same]
    intro p facts reading started bounded compatible within observed
    exact initializerLengths_valid (file := file) (ctx := ctx) (bodies := bodies) (ArrayBindings.InitializerCells.ofList [])
      (fun name member => (framed.typed.names name member).1) started bounded compatible within observed
  have environment : ReachedContext (file := file) ctx model bodies lengths :=
    ⟨original, framed.native.bounds, ready, fun a b => ctx.flow_join a b, modelsRefinement_flow ctx [] full.size,
      fun _ => rfl, fun _ _ => rfl, lengthsValid⟩
  exact reachedDepth_valid (catalog := h.catalog) (mask := {}) environment (file.prefixBytes.length + 2)

theorem initial_path_bounded (ctx : ParseContext) :
    (ActiveFlow.initial ctx.scalarNames (initialFacts ctx.hasArguments)).path.Bounded := by
  change (initialFacts ctx.hasArguments).Bounded
  cases ctx.hasArguments
  · exact Nat.zero_le _
  · exact PathFacts.Context.initial_bounded (Nat.le_refl _)

theorem PackageHeader.sourceReaders_original (h : PackageHeader) {file : OriginalFile} (prior : Prefix)
    (original : file.Valid) (valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes h.frame) :
    (h.sourceReaders file prior valid framed).Original (callerAt h.context) := by
  exact PackageShape.reached_declaration_original
    (h.sourceReaders_valid prior original valid framed)
    (ScalarMetadata.initial_compatible _ _ _) (initial_path_bounded h.context)

theorem PackageHeader.sourceReaders_shape (h : PackageHeader) {file : OriginalFile} (prior : Prefix)
    (valid : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes h.frame)
    (closed : ClosedFunctionContext h.context) :
    PackageShape.ReadersShape (h.sourceReaders file prior valid framed) :=
  PackageShape.reached_declaration_shape (PackageShape.reached_initializer_shape closed (file.prefixBytes.length + 2)) _ _

/-- The package completion uses the one reader selected by the original header.
Its body and closing cursor cannot be supplied by a second declaration scan. -/
noncomputable def readMatchedPackageCompletion (file : OriginalFile) (globals : ParserState)
    (info : PackageBindings.Metadata) (prior : Prefix) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) : Option CompletionResult :=
  let h := packageHeader file.prefixBytes globals info
  let readers := h.sourceReaders file prior valid (packageHeader_frame valid framed typed)
  readPackageCompletion file (fun _ _ => readers) globals info prior

theorem readMatchedPackageCompletion_source {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {prior : Prefix} {out : CompletionResult} (original : file.Valid) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) (started : file.first ≤ globals.position)
    (completed : readMatchedPackageCompletion file globals info prior valid framed typed = some out) :
    let h := packageHeader file.prefixBytes globals info
    let readers := h.sourceReaders file prior valid (packageHeader_frame valid framed typed)
    ∃ body start close, readPackage file (fun _ _ => readers) globals info prior = some body ∧
      BodyAt readers (callerAt h.context) h.frame.position body start close ∧
      out = h.finish globals body.after (h.bodyReads body).stateReads ∧
      ∀ check ∈ body.result.checks (callerAt h.context) (prior.bodies (initialState h.signature.info.stateSchema))
        (initialFlow h.context) h.item.resultDomain, check.InFragment := by
  let h := packageHeader file.prefixBytes globals info
  let entered := packageHeader_frame valid framed typed
  exact readPackageCompletion_schemas (grammars := fun _ _ => h.sourceReaders file prior valid entered)
    started (h.sourceReaders_original prior original valid entered) completed

end Silver.ScalarFunctions.ExpressionFunctions
