module

public import Silver.ScalarCallRoutineExecution
public import Silver.ScalarControlClosedSourceTrace
public import Silver.ScalarInitializerParameterFrames
public import Silver.ScalarInitializerReachedReaders

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
open Predicate Compose Packages PackageBindings Initializers ExpressionFunctions ApplicationPackages

/-- A closed local routine retains only its already completed local callees.
The package table cannot acquire visibility through the enclosing Main frame. -/
def closedPrefix (prior : Prefix) : Prefix := ⟨prior.locals, []⟩

theorem closedPrefix_valid {prior : Prefix} {schema : StateSchema} (valid : prior.Valid schema) :
    (closedPrefix prior).Valid [] where
  localBodies := valid.localBodies
  packageBodies := by intro _ absent; cases absent
  localIndependent := valid.localIndependent
  packageLocalOn := by intro _ absent; cases absent

def localEnvironment (prior : Prefix) : Statements.Environment :=
  ⟨closedPrefix prior, .empty, .empty⟩

theorem closedPrefix_bodies (prior : Prefix) (globals : ScalarFunctions.Frame) :
    (closedPrefix prior).bodies globals = prior.closed := by
  funext id
  cases id with
  | localFunction i => cases i <;> rfl
  | packageFunction i => cases i <;> rfl

/-- The stored declarations are interpreted afresh on every invocation. The
actual tuple is bound only afterwards, exactly as in Function_Body_At. -/
structure LocalFunction where
  file : OriginalFile
  locals : StoredBlock
  bound : ParserState
  resultType : FunctionTypeResult
  tail : Tail

def LocalFunction.context (d : LocalFunction) : ParseContext :=
  procedurePrefixContext d.bound d.locals.control.scalarNames.length

def LocalFunction.start (d : LocalFunction) : ApplicationScan :=
  applicationOf (bodyOf ⟨{d.bound with position := fixedAfter d.file.prefixBytes d.bound.position "begin" true}, false, false⟩)

def LocalFunction.signature (d : LocalFunction) : Signature :=
  ⟨functionDomains d.locals.control, RoutineReturn.domain d.resultType⟩

noncomputable def LocalFunction.run (d : LocalFunction) (prior : Prefix) (values : List ScalarFunctions.Value) :
    Option ScalarFunctions.Value := do
  let stores ← executeDeclarations closedInputs (freshStores emptyFrame) d.locals.rows
  d.tail.run d.context (localEnvironment prior) localLayout
    (closedRuntime (installInputs d.locals.control stores.frame d.signature.formals values) stores)

noncomputable def LocalFunction.asBody (d : LocalFunction) (prior : Prefix) : Body :=
  ⟨d.locals.control.firstParameter, d.signature, fun _ values => d.run prior values⟩

/-- This is an original-source carrier. Its premises are the header and
ordered declaration readings, parameter installation, statement/return readings
and the reader representation invariants; it assumes no execution or result. -/
structure LocalAt (d : LocalFunction) (outer : ParserState) (arguments : Bool) (prior : Prefix)
    (header : ParserState)
    (lengths : ConditionGrammar d.file.prefixBytes) (after : ApplicationScan) : Prop where
  fileValid : d.file.Valid
  headerRead : ClosedHeaderAt d.file.prefixBytes outer arguments false header
  headerValid : Expressions.ValidState d.file.prefixBytes header
  outerValid : Expressions.ValidState d.file.prefixBytes outer
  first : d.file.first ≤ header.position
  firstFormal : 0 < header.firstParameter
  resultRead : d.resultType = functionHeaderResult d.file.prefixBytes outer arguments
  declarations : let scope := closedObjectScope header false prior
    readStoredObjects .closedLocal d.file arguments closedContext scope
      (storedReaders d.file closedContext scope) header emptyFacts = some d.locals
  parameters : ParameterFramesAt d.locals.control d.locals.control.firstParameter d.bound
  body : TailAt d.file d.context (ExpressionFunctions.localCatalog header)
    ((closedPrefix prior).bodies emptyFrame) localLayout lengths d.start d.tail after d.resultType
  bodyScope : d.tail.statements.Silent ∧ d.tail.statements.NoProcedures
  bodyReaders : Statements.ReaderFacts d.file d.context (ExpressionFunctions.localCatalog header)
    ((closedPrefix prior).bodies emptyFrame) lengths
  arrays : d.context.ArraysReady d.file.prefixBytes
  canonicalLengths : lengths = initializerLengths d.file.prefixBytes d.context
  anchored : ClosedPhysical.SourceTrace d.file d.context (ExpressionFunctions.localCatalog header) {}
    ((closedPrefix prior).bodies emptyFrame) d.start .returnOnly false d.tail.statements

theorem header_pure {text outer arguments proc header}
    (source : ClosedHeaderAt text outer arguments proc header) : header.pure = true := by
  cases source with
  | function parsed =>
    change (parametersAt _ _ _).pure = true
    rw [parametersAt_fields parsed]; rfl
  | procedure parsed =>
    change (procedureHeaderParameters _ _ _).pure = true
    rw [procedureHeaderParameters_fields parsed]; rfl

theorem LocalAt.contextPure {d outer arguments prior header lengths after}
    (source : LocalAt d outer arguments prior header lengths after) : d.context.pure = true := by
  have locals := source.headerRead.bodyRanges (readStoredObjects_source source.declarations)
  change d.bound.pure = true
  calc
    d.bound.pure = d.locals.control.pure := by
      have preserved := congrArg ParserState.pure source.parameters.fields
      exact preserved
    _ = header.pure := by
      have preserved := congrArg ParserState.pure locals.fields
      exact preserved
    _ = true := header_pure source.headerRead

/-- The original closed header excludes observable statement effects, so
returning just the function value discards no output or rejection event. -/
theorem LocalAt.noArguments {d outer arguments prior header lengths after}
    (source : LocalAt d outer arguments prior header lengths after) : d.context.hasArguments = false := by
  have locals := source.headerRead.bodyRanges (readStoredObjects_source source.declarations)
  have absent := (congrArg ParserState.dynamicFirst source.parameters.fields).trans
    ((congrArg ParserState.dynamicFirst locals.fields).trans source.headerRead.emptyObjects.2.2.2)
  change decide (d.bound.dynamicFirst ≠ 0) = false
  rw [absent]
  rfl

theorem LocalAt.bodyEffects {d outer arguments prior header lengths after}
    (source : LocalAt d outer arguments prior header lengths after)
    {env layout state out} (ran : ControlBlocks.Block.run d.context env layout state d.tail.statements = some out) :
    out.effects = state.effects :=
  d.tail.statements.silent_effects source.bodyScope.1 source.bodyScope.2 ran

/-- A source-derived local definition is callable over its entire declared
formal product, including unused routines. Its value is the original tail's
value after that invocation's actual initializer and statement execution. -/
theorem LocalAt.sound {d outer arguments prior header lengths after}
    (source : LocalAt d outer arguments prior header lengths after)
    {schema : StateSchema} (safe : prior.Valid schema) (allowed : State → Prop) :
    (d.asBody prior).Sound allowed := by
  intro _ _ values fitting
  have elaboration := source.headerRead.originalElaboration source.fileValid source.outerValid source.first prior safe source.declarations
  obtain ⟨stores, initialized, fit⟩ := elaboration.functionInvocation source.headerRead
    (readStoredObjects_source source.declarations) source.headerValid source.firstFormal source.parameters fitting
  have runtimeFits :
      (closedRuntime (installInputs d.locals.control stores.frame d.signature.formals values) stores).Fits
        d.context localLayout [] (d.context.flow d.start.scan.facts) := by
    have facts : d.start.scan.facts = procedurePrefixFacts d.bound d.locals.control.scalarNames.length := by
      change ActiveFlow.initial (ScalarExpression.bodyEnvironment d.bound.scalarNames)
          (Predicate.initialFacts (decide (d.bound.dynamicFirst ≠ 0) || false)) =
        ActiveFlow.initial (ScalarExpression.bodyEnvironment d.bound.scalarNames)
          (Predicate.initialFacts (decide (d.bound.dynamicFirst ≠ 0)))
      rw [Bool.or_false]
    rw [facts]
    exact fit
  have emptyValid : StateSchema.Valid [] := by simp [StateSchema.Valid]
  obtain ⟨checks, value, _, _, executed, contained⟩ := source.body.checked_run (env := localEnvironment prior) (reference := emptyFrame) source.bodyReaders source.arrays
    (closedPrefix_valid safe)
    ⟨ScalarProcedures.LocalTable.empty_valid, SharedEnvironment.empty_typed [],
      SharedEnvironment.empty_localOn.footprints, RoutineLibrary.empty_validProcedures []⟩
    (d.tail.statements.noProcedures_match source.bodyScope.2 _) (d.tail.statements.localBinders)
    emptyValid (localLayout_context d.context.analysis) runtimeFits
  refine ⟨value, ?_, contained⟩
  change d.run prior values = some value
  rw [LocalFunction.run, initialized]
  exact executed

theorem LocalFunction.independent (d : LocalFunction) (prior : Prefix) : CallerIndependent (d.asBody prior) :=
  fun _ _ _ => rfl

noncomputable def LocalFunction.initializerChecks (d : LocalFunction) (arguments : Bool) (header : ParserState) (prior : Prefix) :
    Option (List Predicate.Check) :=
  let scope := closedObjectScope header false prior
  readStoredChecks .closedLocal d.file arguments closedContext scope
    (storedReaders d.file closedContext scope) header emptyFacts

/-- Initializer and body/return schemas are derived without invoking this
definition. Earlier callees are the already checked declaration prefix. -/
theorem LocalAt.checked {d outer arguments prior header lengths after}
    (source : LocalAt d outer arguments prior header lengths after)
    {schema : StateSchema} (safe : prior.Valid schema) :
    ∃ initChecks bodyChecks,
      d.initializerChecks arguments header prior = some initChecks ∧
      (∀ check ∈ initChecks, check.InFragment) ∧
      d.tail.check d.context localLayout ((closedPrefix prior).bodies emptyFrame) (d.context.flow d.start.scan.facts)
        (RoutineReturn.domain d.resultType) = some bodyChecks ∧ discharged bodyChecks = true := by
  have elaboration := source.headerRead.originalElaboration source.fileValid source.outerValid source.first prior safe source.declarations
  obtain ⟨initChecks, initChecked, initDischarged⟩ := elaboration.obligations
  obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := source.body.checked source.bodyReaders source.arrays
  exact ⟨initChecks, bodyChecks, initChecked, initDischarged, bodyChecked, bodyDischarged⟩

theorem LocalAt.append_valid {d outer arguments prior header lengths after}
    (source : LocalAt d outer arguments prior header lengths after)
    {schema : StateSchema} (safe : prior.Valid schema) : (prior.appendLocal (d.asBody prior)).Valid schema :=
  prior.appendLocal_valid safe (source.sound safe) (d.independent prior)

end Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
