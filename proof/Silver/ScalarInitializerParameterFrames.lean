module

public import Silver.ScalarInitializerClosedFrameValidity
public import Silver.ScalarCallMixedStatements
public import Silver.ProcedureFrameArrays

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Predicate Compose Packages

/-- Read-only nominal array inputs occupy their own view slots. Integer and
Boolean formals follow the corresponding local declarations in each store. -/
def installInputs (locals : ParserState) (frame : Frame) (formals : List ScalarType) (values : List Value) : Frame :=
  bindArguments locals.scalarNames.length locals.booleanNames.length formals values
    {frame with integers := bindArrayArguments 1 formals values frame.integers}

def functionDomains (locals : ParserState) : List ScalarType :=
  formalTypes locals.functions locals.firstParameter
    (locals.functions.parameters.length + 1 - locals.firstParameter) locals.arrayNames.types

def procedureFormals (locals : ParserState) : List ScalarProcedures.Formal :=
  ProcedureBindings.formalModels locals.procedures (procedureFormalStart locals)
    (locals.procedures.parameters.length + 1 - procedureFormalStart locals) locals.arrayNames.types

theorem procedureFormals_bare (locals : ParserState) (bare : locals.firstProcedureParameter = 0) :
    procedureFormals locals = [] := by
  simp [procedureFormals, procedureFormalStart, bare, ProcedureBindings.formalModels]

def closedRuntime (frame : Frame) (stores : Stores) : Mixed.Statements.Runtime :=
  ⟨⟨emptyFrame, frame⟩, fun i => (stores.texts i).bytes, [], true, []⟩

private theorem ClosedDeclarationFrame.localFit {file : OriginalFile} {outer arguments proc header state facts stores}
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments proc header)
    (locals : ClosedDeclarationFrame header state facts) (fitting : facts.Fits closedInputs stores) :
    Integer.Fits (ArrayViews.analysis state.arrayNames.names (functionScalarAnalysis state state.scalarNames.length)).declared
      stores.frame.integers := by
  have empty := (congrArg (fun s : ParserState => s.arrayNames.names) locals.fields).trans parsed.emptyObjects.2.1
  rw [empty, ArrayViews.analysis_nil]
  change Integer.Fits (ScalarExpression.ranges (ScalarExpression.bodyEnvironment state.scalarNames)) _
  rw [locals.ranges]
  exact fitting.body

/-- In a non-elaborating routine body, Initial_Flow uses the body environment
and the declared domains of all the named array views. -/
theorem closedInitialFlow (state : ParserState) (count : Nat) (absent : state.dynamicFirst = 0) :
    let ctx := procedurePrefixContext state count
    ctx.flow (procedurePrefixFacts state count) = ⟨entryContext, ctx.analysis.declared⟩ := by
  dsimp only
  simp only [procedurePrefixFacts, ParseContext.flow, ParseContext.analysis, ArrayViews.analysis, ArrayFlow.analysis,
    ArrayFlow.ranges, ArrayBindings.viewRanges, ArrayBindings.viewElaborating, ScalarMetadata.analysis, ActiveFlow.initial_model]
  change (⟨Predicate.initialFacts (decide (state.dynamicFirst ≠ 0)), _⟩ : Flow) = _
  rw [absent]
  rfl

theorem closedRuntime_fits
    (frame : Frame) (stores : Stores) (state : ParserState) (count : Nat)
    (strings : state.names = []) (absent : state.dynamicFirst = 0)
    (fit : Integer.Fits (procedurePrefixContext state count).analysis.declared frame.integers) :
    (closedRuntime frame stores).Fits (procedurePrefixContext state count) localLayout []
      ((procedurePrefixContext state count).flow (procedurePrefixFacts state count)) := by
  rw [closedInitialFlow state count absent]
  refine ⟨(fun _ absent => by cases absent), fit, ?_, ⟨entryContext_allows _, fit⟩, by simp [closedRuntime]⟩
  change Bindings.Fits state.names.shape [] _
  rw [strings]
  intro i info present
  simp [Bindings.BindingEnvironment.shape, Bindings.BindingEnvironment.get] at present

theorem localLayout_context (analysis : Integer.Analysis) : localLayout.Context [] analysis := by
  constructor
  · intro left right same
    cases left <;> cases right <;> simp_all [localLayout, FrameLayout.place]
  · intro _ _ _ selected; cases selected
  · intro _ absent; cases absent
  · intro _ _ selected; cases selected

/-- The actual function parameter traversal determines the body context,
including the start of the array-view suffix. Locals come from this call's
initializer execution. -/
theorem ClosedDeclarationFrame.functionInputs {file : OriginalFile} {outer arguments header state facts stores final}
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments false header)
    (locals : ClosedDeclarationFrame header state facts) (fitting : facts.Fits closedInputs stores)
    (source : ParameterFramesAt state state.firstParameter final) (valid : Expressions.ValidState file.prefixBytes state)
    (first : 0 < state.firstParameter) {values} (actuals : ArgumentsFit (functionDomains state) values) :
    (closedRuntime (installInputs state stores.frame (functionDomains state) values) stores).Fits
      (procedurePrefixContext final state.scalarNames.length) localLayout []
      ((procedurePrefixContext final state.scalarNames.length).flow (procedurePrefixFacts final state.scalarNames.length)) := by
  have names := (congrArg ParserState.names source.fields).trans ((congrArg ParserState.names locals.fields).trans parsed.emptyObjects.2.2.1)
  have absent := (congrArg ParserState.dynamicFirst source.fields).trans ((congrArg ParserState.dynamicFirst locals.fields).trans parsed.emptyObjects.2.2.2)
  apply closedRuntime_fits _ _ _ _ names absent
  change Integer.Fits (ArrayViews.analysis final.arrayNames.names (functionScalarAnalysis final state.scalarNames.length)).declared _
  rw [source.arrayAnalysis valid first state.scalarNames.length (Nat.le_refl _), parameterAnalysis_declared]
  have noArrays := (congrArg (fun s : ParserState => s.arrayNames.names) locals.fields).trans parsed.emptyObjects.2.1
  have ready := locals.localFit parsed fitting
  rw [noArrays, ArrayViews.analysis_nil] at ready
  rw [noArrays, List.length_nil, Nat.zero_add, ArrayViews.analysis_nil]
  exact bindArguments_fits actuals _ _ _ _ (bindArrayArguments_fits actuals 1 _ _ ready)

/-- The procedure's readable in and in out formals are installed before
its output-only prefix. Output parameters remain absent from this runtime. -/
theorem ClosedDeclarationFrame.procedureInputs {file : OriginalFile} {outer arguments header state facts stores final}
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments true header)
    (locals : ClosedDeclarationFrame header state facts) (fitting : facts.Fits closedInputs stores)
    (source : ProcedureInputFramesAt state (procedureFormalStart state) final) (valid : Expressions.ValidState file.prefixBytes state)
    {values} (actuals : ArgumentsFit (ScalarProcedures.inputTypes (procedureFormals state)) values) :
    (closedRuntime (installInputs state stores.frame (ScalarProcedures.inputTypes (procedureFormals state)) values) stores).Fits
      (procedurePrefixContext final state.scalarNames.length) localLayout []
      ((procedurePrefixContext final state.scalarNames.length).flow (procedurePrefixFacts final state.scalarNames.length)) := by
  have names := (congrArg ParserState.names source.fields).trans ((congrArg ParserState.names locals.fields).trans parsed.emptyObjects.2.2.1)
  have absent := (congrArg ParserState.dynamicFirst source.fields).trans ((congrArg ParserState.dynamicFirst locals.fields).trans parsed.emptyObjects.2.2.2)
  apply closedRuntime_fits _ _ _ _ names absent
  change Integer.Fits (ArrayViews.analysis final.arrayNames.names (functionScalarAnalysis final state.scalarNames.length)).declared _
  rw [source.arrayAnalysis valid (procedureFormalStart_positive _) state.scalarNames.length (Nat.le_refl _), ScalarProcedures.parameterAnalysis_declared,
    ScalarProcedures.inputFormals_domains]
  have noArrays := (congrArg (fun s : ParserState => s.arrayNames.names) locals.fields).trans parsed.emptyObjects.2.1
  have ready := locals.localFit parsed fitting
  rw [noArrays, ArrayViews.analysis_nil] at ready
  rw [noArrays, List.length_nil, Nat.zero_add, ArrayViews.analysis_nil]
  exact bindArguments_fits actuals _ _ _ _ (bindArrayArguments_fits actuals 1 _ _ ready)

/-- The very store produced by the retained declarations is the base of both
formal-binding passes. The incoming call tuple may contain nominal arrays. -/
theorem ObjectElaboration.functionInvocation {file : OriginalFile} {outer arguments header s readers result rawChecks bound values}
    (elaboration : ObjectElaboration file closedContext emptyFacts closedInputs (freshStores emptyFrame) result rawChecks)
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments false header)
    (source : StoredObjectsAt .closedLocal file arguments closedContext s readers header emptyFacts result)
    (valid : Expressions.ValidState file.prefixBytes header) (positive : 0 < header.firstParameter)
    (parameters : ParameterFramesAt result.control result.control.firstParameter bound)
    (actuals : ArgumentsFit (functionDomains result.control) values) :
    ∃ stores, executeDeclarations closedInputs (freshStores emptyFrame) result.rows = some stores ∧
      (closedRuntime (installInputs result.control stores.frame (functionDomains result.control) values) stores).Fits
        (procedurePrefixContext bound result.control.scalarNames.length) localLayout []
        ((procedurePrefixContext bound result.control.scalarNames.length).flow (procedurePrefixFacts bound result.control.scalarNames.length)) := by
  have locals := parsed.bodyRanges source
  have ready := source.closedValid valid (parsed.emptyObjects.1 ▸ ScalarMetadata.headerReady_empty)
  obtain ⟨stores, ran, fitting, _, _⟩ := elaboration.execution
  exact ⟨stores, ran, locals.functionInputs parsed fitting parameters ready.1
    ((congrArg ParserState.firstParameter locals.fields).symm ▸ positive) actuals⟩

/-- The fixed read frame for all out initializers includes the source locals
and exactly the procedure inputs of this invocation. -/
theorem ObjectElaboration.procedureInvocation {file : OriginalFile} {outer arguments header s readers result rawChecks bound values}
    (elaboration : ObjectElaboration file closedContext emptyFacts closedInputs (freshStores emptyFrame) result rawChecks)
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments true header)
    (source : StoredObjectsAt .closedLocal file arguments closedContext s readers header emptyFacts result)
    (valid : Expressions.ValidState file.prefixBytes header)
    (parameters : ProcedureInputFramesAt result.control (procedureFormalStart result.control) bound)
    (actuals : ArgumentsFit (ScalarProcedures.inputTypes (procedureFormals result.control)) values) :
    ∃ stores, executeDeclarations closedInputs (freshStores emptyFrame) result.rows = some stores ∧
      (closedRuntime (installInputs result.control stores.frame (ScalarProcedures.inputTypes (procedureFormals result.control)) values) stores).Fits
        (procedurePrefixContext bound result.control.scalarNames.length) localLayout []
        ((procedurePrefixContext bound result.control.scalarNames.length).flow (procedurePrefixFacts bound result.control.scalarNames.length)) := by
  have locals := parsed.bodyRanges source
  have ready := source.closedValid valid (parsed.emptyObjects.1 ▸ ScalarMetadata.headerReady_empty)
  obtain ⟨stores, ran, fitting, _, _⟩ := elaboration.execution
  exact ⟨stores, ran, locals.procedureInputs parsed fitting parameters ready.1 actuals⟩

end Silver.ScalarFunctions.Initializers
