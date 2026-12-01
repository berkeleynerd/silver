module

public import Silver.ScalarInitializerMainExecution
public import Silver.ScalarInitializerClosedPhysical
public import Silver.ScalarExpressionFunctionNativeBody

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk

/-- Expression_Body reads its physical catalogue and the original source
at the parameter-bound cursor, using Ordinary_Input and Initial_Flow. -/
noncomputable def expression (invocation : OriginalFile) (text : Source) (ctx : ParseContext)
    (position : Nat) (mark : FunctionTypeResult) (catalog : Visibility.Catalog) : NativeInput.Result :=
  let file := CatalogOperands.fileAt invocation text
  let facts := ActiveFlow.initial ctx.scalarNames (Predicate.initialFacts ctx.hasArguments)
  let calls := NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow
    (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx)
  NativeBody.implementation.eval text calls mark (fixedAfter text position "(" false)

private theorem ordinaryLengths {file : OriginalFile} {ctx : ParseContext} {bodies : Bodies}
    (sizes : ∀ info ∈ ctx.names, info.staticLength ≤ maxSourceLength) :
    (initializerLengths file.prefixBytes ctx).Valid ctx ctx.flow bodies := by
  have flow : (fun facts => ArrayBindings.InitializerCells.flow ctx facts (ArrayBindings.InitializerCells.ofList [])) = ctx.flow := by
    funext facts
    exact ArrayBindings.InitializerCells.flow_singletons ctx facts []
  rw [← flow]
  intro p facts reading started bounded compatible within observed
  exact initializerLengths_valid (file := file) (bodies := bodies) (ArrayBindings.InitializerCells.ofList []) sizes
    started bounded compatible within observed

/-- The parameter frame preserves the header's empty text namespace. The
source readers use the same context, refinement and array projection as the
native expression body. -/
theorem expressionGrammar {file : OriginalFile} {outer arguments} (valid : file.Valid) (prior : Prefix)
    (header : FunctionHeaderReady file.prefixBytes outer arguments)
    (bound : (parameterFrame file.prefixBytes (functionHeaderFrame file.prefixBytes outer arguments)).position ≠ 0) :
    let h := functionHeaderFrame file.prefixBytes outer arguments
    let c := boundContext h (parameterFrame file.prefixBytes h)
    (reachedSource file c (localCatalog h) NativeInput.ordinary.mask c.flow prior.closed
      (initializerLengths file.prefixBytes c)).Valid c c.flow prior.closed := by
  let h := functionHeaderFrame file.prefixBytes outer arguments
  let c := boundContext h (parameterFrame file.prefixBytes h)
  have params : ParameterFramesAt h h.firstParameter (parameterFrame file.prefixBytes h) := parameterFrames_reading bound
  have closed : c.names = [] := by
    change (parameterFrame file.prefixBytes h).names = []
    rw [params.fields]
    exact header.closed.noNames
  have integers : ScalarMetadata.HeaderReady h.scalarNames := header.emptyIntegers ▸ ScalarMetadata.headerReady_empty
  have ready : ScalarMetadata.ContextReady c.scalarNames c.declarationCount c.elaborating :=
    parameterFrame_contextReady header.valid integers header.firstPositive bound
  have names : NamesBoundsValid c.names := by
    rw [closed]
    intro index info selected
    simp [Bindings.BindingEnvironment.get] at selected
  have sizes : ∀ info ∈ c.names, info.staticLength ≤ maxSourceLength := by rw [closed]; intro _ member; cases member
  have environment : ReachedContext (file := file) c c.flow prior.closed (initializerLengths file.prefixBytes c) :=
    ⟨valid, names, ready, fun a b => c.flow_join a b, modelsRefinement_flow c [] ready.size,
      fun _ => rfl, fun _ _ => rfl, ordinaryLengths sizes⟩
  exact reachedDepth_valid environment _

attribute [local irreducible] NativeInput.callsAt reachedSource ExpressionFunctions.readBody initializerLengths

/-- The complete result, including its read set, corresponds to the one
expression-function body selected by the actual written header. -/
theorem expressionResult {file : OriginalFile} {outer arguments} (valid : file.Valid) (prior : Prefix)
    (header : FunctionHeaderReady file.prefixBytes outer arguments) (known : prior.Matches outer)
    (bound : (parameterFrame file.prefixBytes (functionHeaderFrame file.prefixBytes outer arguments)).position ≠ 0)
    (started : file.first ≤ (functionHeaderFrame file.prefixBytes outer arguments).position) :
    let h := functionHeaderFrame file.prefixBytes outer arguments
    let installed := parameterFrame file.prefixBytes h
    let c := boundContext h installed
    let catalog := localCatalog h
    let mark := functionHeaderResult file.prefixBytes outer arguments
    expression file file.prefixBytes c installed.position mark catalog = NativeBody.projected ⟨c, catalog, none⟩
      (ExpressionFunctions.readBody (localReaders file prior c catalog) (callerAt c) prior.closed installed.position
        (initialFlow c) (RoutineReturn.domain mark)) := by
  let h := functionHeaderFrame file.prefixBytes outer arguments
  let installed := parameterFrame file.prefixBytes h
  let c := boundContext h installed
  let catalog := localCatalog h
  let mark := functionHeaderResult file.prefixBytes outer arguments
  let facts := ActiveFlow.initial c.scalarNames (Predicate.initialFacts c.hasArguments)
  have params : ParameterFramesAt h h.firstParameter installed := parameterFrames_reading bound
  have same : SameDeclarations (CatalogDeclarations.lookup catalog c.arrayTypes) prior.closed := by
    have types : c.arrayTypes = h.arrayNames.types := by
      change installed.arrayNames.types = h.arrayNames.types
      rw [params.fields]
    rw [types]
    exact ClosedPhysical.closedMatched h false prior (ClosedPhysical.functionHeader_matches known header)
  have samePosition : installed.position = h.position := by rw [params.fields]
  have position : file.first ≤ installed.position := samePosition ▸ started
  dsimp only
  unfold expression
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  change NativeBody.implementation.eval file.prefixBytes (NativeInput.callsAt file c catalog NativeInput.ordinary facts c.flow
    (CatalogDeclarations.lookup catalog c.arrayTypes) (initializerLengths file.prefixBytes c)) mark
    (fixedAfter file.prefixBytes installed.position "(" false) = _
  rw [NativeInput.callsAt_declarations file c catalog NativeInput.ordinary facts c.flow (initializerLengths file.prefixBytes c) same]
  exact NativeBody.expression_body mark position (expressionGrammar valid prior header bound)
    (ScalarMetadata.initial_compatible _ _ _) (initial_path_bounded c)

end Silver.ScalarFunctions.Initializers.MainPhysical
