module

public import Silver.ScalarCallLocalFunction
public import Silver.ScalarCallProcedureBodyNative
public import Silver.ScalarOutputPrefixClosedAssignments

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
open Predicate Compose Packages PackageBindings Initializers ExpressionFunctions ApplicationPackages

/-- The closed procedure retains its actual per-call object rows, fixed output
reader and statement body. Return values come from that body's resulting cells. -/
structure LocalProcedure where
  file : OriginalFile
  locals : StoredBlock
  bound : ParserState
  ready : ParserState
  outputs : List OutputPrefix.Row
  statements : ControlBlocks.Block

def LocalProcedure.inputStart (d : LocalProcedure) : ParserState :=
  {d.bound with position := fixedAfter d.file.prefixBytes d.bound.position "begin" true}

def LocalProcedure.context (d : LocalProcedure) : ParseContext :=
  ProcedureBodyNative.procedureContext d.ready d.locals.control.scalarNames.length

def LocalProcedure.start (d : LocalProcedure) : ApplicationScan :=
  applicationOf (bodyFor ⟨d.ready, decide (d.ready.position > d.inputStart.position), false⟩ true)

theorem LocalProcedure.entryFlow (d : LocalProcedure) :
    let count := d.locals.control.scalarNames.length
    let ctx := procedurePrefixContext d.ready count
    d.context.flow d.start.scan.facts =
      {ctx.flow (procedurePrefixFacts d.ready count) with path := PathFacts.Context.initial maxSourceLength} := by
  dsimp only
  apply congrArg (fun path => (⟨path, ((procedurePrefixContext d.ready d.locals.control.scalarNames.length).flow
    (procedurePrefixFacts d.ready d.locals.control.scalarNames.length)).scalars⟩ : Flow))
  change Predicate.initialFacts (decide (d.ready.dynamicFirst ≠ 0) || true) = _
  simp [Predicate.initialFacts]

def LocalProcedure.signature (d : LocalProcedure) : ScalarProcedures.Signature :=
  ⟨procedureFormals d.locals.control⟩

def LocalProcedure.targets (d : LocalProcedure) : List Target :=
  ScalarProcedures.outputTargets d.locals.control.scalarNames.length d.locals.control.booleanNames.length
    d.bound.scalarNames.length d.bound.booleanNames.length d.signature.formals

def procedureEnvironment (prior : Prefix) (earlier : ScalarProcedures.LocalTable) : Statements.Environment :=
  ⟨closedPrefix prior, earlier, .empty⟩

def outputValue (frame : ScalarFunctions.Frame) : Target → ScalarFunctions.Value
  | .integer identity _ => .integer (frame.integers identity)
  | .boolean identity => .boolean (frame.booleans identity)

def OutputLayout (analysis : Integer.Analysis) (targets : List Target) : Prop :=
  ∀ target ∈ targets, match target with
    | .integer identity bounds => analysis.declared identity = some bounds
    | .boolean _ => True

theorem outputValues_fit {analysis : Integer.Analysis} {targets : List Target} {frame : ScalarFunctions.Frame}
    (layout : OutputLayout analysis targets) (fit : Integer.Fits analysis.declared frame.integers) :
    ArgumentsFit (targets.map ScalarProcedures.targetType) (targets.map (outputValue frame)) := by
  induction targets with
  | nil => trivial
  | cons target targets ih =>
    refine ⟨?_, ih (fun item member => layout item (List.mem_cons_of_mem _ member))⟩
    have known := layout target (List.mem_cons_self ..)
    cases target with
    | integer identity bounds => exact fit identity bounds known
    | boolean identity => trivial

noncomputable def LocalProcedure.run (d : LocalProcedure) (prior : Prefix)
    (earlier : ScalarProcedures.LocalTable) (world : ScalarProcedures.World) (values : List ScalarFunctions.Value) :
    Option ScalarProcedures.Return := do
  let stores ← executeDeclarations closedInputs (freshStores emptyFrame) d.locals.rows
  let initial := closedRuntime
    (installInputs d.locals.control stores.frame (ScalarProcedures.inputTypes d.signature.formals) values) stores
  let initialized ← OutputPrefix.execute d.inputStart d.locals.control.scalarNames.length
    ((closedPrefix prior).bodies emptyFrame) localLayout OutputPrefix.Row.closedCell d.outputs initial
  let final ← ControlBlocks.Block.run d.context (procedureEnvironment prior earlier) localLayout
    (initialized.enterProcedure world) d.statements
  return ⟨d.targets.map (outputValue final.shared.locals), final.effects⟩

def LocalProcedure.bodyCheck (d : LocalProcedure) (prior : Prefix) : Option Statements.CheckResult :=
  ControlBlocks.Block.check d.context localLayout ((closedPrefix prior).bodies emptyFrame)
    (d.context.flow d.start.scan.facts) d.statements

noncomputable def LocalProcedure.initializerChecks (d : LocalProcedure) (arguments : Bool) (header : ParserState) (prior : Prefix) :
    Option (List Predicate.Check) :=
  let scope := closedObjectScope header true prior
  readStoredChecks .closedLocal d.file arguments closedContext scope
    (storedReaders d.file closedContext scope) header emptyFacts

/-- All premises describe the original scanner and its frame layout. In
particular, neither fitting results nor safe body execution are premises. -/
structure ProcedureAt (d : LocalProcedure) (outer : ParserState) (arguments : Bool) (prior : Prefix)
    (earlier : ScalarProcedures.LocalTable) (header : ParserState) (lengths : ConditionGrammar d.file.prefixBytes) (after : ApplicationScan) : Prop where
  fileValid : d.file.Valid
  headerRead : ClosedHeaderAt d.file.prefixBytes outer arguments true header
  headerValid : Expressions.ValidState d.file.prefixBytes header
  outerValid : Expressions.ValidState d.file.prefixBytes outer
  first : d.file.first ≤ header.position
  declarations : let scope := closedObjectScope header true prior
    readStoredObjects .closedLocal d.file arguments closedContext scope
      (storedReaders d.file closedContext scope) header emptyFacts = some d.locals
  parameters : ProcedureInputFramesAt d.locals.control (procedureFormalStart d.locals.control) d.bound
  inputValid : Expressions.ValidState d.file.prefixBytes d.inputStart
  inputFirst : d.file.first ≤ d.inputStart.position
  outputs : OutputPrefix.SourceAt d.file d.inputStart d.locals.control.scalarNames.length
    (ProcedureBodyNative.closedCatalog header) ((closedPrefix prior).bodies emptyFrame) lengths
    (OutputPrefix.formalWindow d.inputStart) d.inputStart d.outputs d.ready
  outputReaders : let ctx := procedurePrefixContext d.inputStart d.locals.control.scalarNames.length
    (reachedSource d.file ctx (ProcedureBodyNative.closedCatalog header) ⟨0, 0⟩ (fun facts => ctx.flow facts)
      ((closedPrefix prior).bodies emptyFrame) lengths).Valid ctx (fun facts => ctx.flow facts) ((closedPrefix prior).bodies emptyFrame)
  body : ControlBlocks.Composition d.file d.context (ProcedureBodyNative.closedCatalog header)
    ((closedPrefix prior).bodies emptyFrame) localLayout lengths d.start d.statements after
  bodyCalls : d.statements.CallsMatch (procedureEnvironment prior earlier)
  bodyReaders : Statements.ReaderFacts d.file d.context (ProcedureBodyNative.closedCatalog header)
    ((closedPrefix prior).bodies emptyFrame) lengths
  modes : ∀ formal ∈ d.signature.formals, formal.mode = .input ∨ formal.domain.IsScalar
  canonicalLengths : lengths = initializerLengths d.file.prefixBytes
    (procedurePrefixContext d.inputStart d.locals.control.scalarNames.length)
  anchored : ClosedPhysical.SourceTrace d.file d.context (ProcedureBodyNative.closedCatalog header) header.procedures
    ((closedPrefix prior).bodies emptyFrame) d.start .endOnly
    (!decide (d.ready.position > d.inputStart.position)) d.statements

theorem ProcedureAt.contextPure {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) : d.context.pure = true := by
  have locals := source.headerRead.bodyRanges (readStoredObjects_source source.declarations)
  change d.ready.pure = true
  calc
    d.ready.pure = d.bound.pure := by
      have preserved := congrArg ParserState.pure source.outputs.fields
      exact preserved
    _ = d.locals.control.pure := by
      have preserved := congrArg ParserState.pure source.parameters.fields
      exact preserved
    _ = header.pure := by
      have preserved := congrArg ParserState.pure locals.fields
      exact preserved
    _ = true := header_pure source.headerRead

theorem ProcedureAt.noArguments {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) : d.context.hasArguments = false := by
  have locals := source.headerRead.bodyRanges (readStoredObjects_source source.declarations)
  have absent := (congrArg ParserState.dynamicFirst source.parameters.fields).trans
    ((congrArg ParserState.dynamicFirst locals.fields).trans source.headerRead.emptyObjects.2.2.2)
  have ready := (congrArg ParserState.dynamicFirst source.outputs.fields).trans absent
  change decide (d.ready.dynamicFirst ≠ 0) = false
  rw [ready]
  rfl

theorem ProcedureAt.noNames {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) : d.ready.names = [] := by
  have locals := source.headerRead.bodyRanges (readStoredObjects_source source.declarations)
  have absent := (congrArg ParserState.names source.parameters.fields).trans
    ((congrArg ParserState.names locals.fields).trans source.headerRead.emptyObjects.2.2.1)
  exact (congrArg ParserState.names source.outputs.fields).trans absent

theorem ProcedureAt.outputLayout {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) : OutputLayout d.context.analysis d.targets := by
  have declarations := readStoredObjects_source source.declarations
  have valid := declarations.closedValid source.headerValid
    (source.headerRead.emptyObjects.1 ▸ ScalarMetadata.headerReady_empty)
  intro target member
  cases target with
  | boolean => trivial
  | integer identity bounds =>
    exact OutputPrefix.SourceAt.outputTargetRange source.parameters source.outputs valid.1 member

/-- Every fitting invocation of this source procedure has the same complete
body-entry runtime under ordered assignment and the checked vector installation.
The source grammar and earlier closed declarations supply read preservation. -/
theorem ProcedureAt.outputAssignments {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) {schema : StateSchema} (safe : prior.Valid schema)
    {initial : Statements.Runtime} (inputFit : let frame := d.inputStart; let count := d.locals.control.scalarNames.length
      initial.Fits (procedurePrefixContext frame count) localLayout []
        ((procedurePrefixContext frame count).flow (procedurePrefixFacts frame count))) :
    let frame := d.inputStart
    let count := d.locals.control.scalarNames.length
    let bodies := (closedPrefix prior).bodies emptyFrame
    discharged (OutputPrefix.schemas frame count bodies d.outputs) = true ∧ ∃ values,
      OutputPrefix.execute frame count bodies localLayout OutputPrefix.Row.closedCell d.outputs initial =
        OutputPrefix.runOutputs frame count bodies d.outputs initial ∧
      OutputPrefix.runOutputs frame count bodies d.outputs initial =
        some (OutputPrefix.installOutputs frame (d.outputs.map (OutputPrefix.Row.domain frame count)) values initial) ∧
      (OutputPrefix.installOutputs frame (d.outputs.map (OutputPrefix.Row.domain frame count)) values initial).Fits
        (procedurePrefixContext d.ready count) localLayout []
        ((procedurePrefixContext d.ready count).flow (procedurePrefixFacts d.ready count)) := by
  obtain ⟨checked, values, read, typed, frozen, installed⟩ := source.outputs.installed
    (reached := (closedPrefix prior).bodies emptyFrame) source.outputReaders
    source.inputFirst source.inputValid.1 source.inputValid (by intro _; rfl)
    (fun id body selected _ => ExpressionFunctions.Prefix.closed_sound safe (id := id)
      (by simpa only [closedPrefix_bodies] using selected) _) inputFit
  have pureFrame : d.inputStart.pure = true :=
    (congrArg ParserState.pure source.outputs.fields).symm.trans source.contextPure
  have independent (id : Callee) (b : Body) (selected : (closedPrefix prior).bodies emptyFrame id = some b) :
      CallerIndependent b := by
    rw [closedPrefix_bodies] at selected
    cases id with
    | packageFunction => cases selected
    | localFunction i =>
      cases i with
      | zero => cases selected
      | succ i =>
        exact safe.localIndependent b (List.mem_of_getElem? (show prior.locals[i]? = some b from selected))
  exact ⟨checked, values, source.outputs.sequential_eq source.inputValid pureFrame source.canonicalLengths
    independent read (source.outputs.outputDomains.symm ▸ typed), frozen, installed⟩

/-- An invocation initializes the locals, executes the written output assignments
and statement body in order, and reads the resulting formal cells. -/
theorem ProcedureAt.invocation {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) {schema : StateSchema}
    (safe : prior.Valid schema) (earlierValid : earlier.Valid)
    {world : ScalarProcedures.World} (permitted : world.Fits)
    {values : List ScalarFunctions.Value} (fitting : ArgumentsFit (ScalarProcedures.inputTypes d.signature.formals) values) :
    ∃ initChecks bodyChecks result,
      d.initializerChecks arguments header prior = some initChecks ∧
      (∀ check ∈ initChecks, check.InFragment) ∧
      d.bodyCheck prior = some ⟨d.context.flow after.scan.facts, bodyChecks⟩ ∧
      discharged (OutputPrefix.schemas d.inputStart d.locals.control.scalarNames.length
        ((closedPrefix prior).bodies emptyFrame) d.outputs ++ bodyChecks) = true ∧
      d.run prior earlier world values = some result ∧
      result.Fits (ScalarProcedures.outputTypes d.signature.formals) (ProcedureEffects.ofMetadata after.completedEffects) world := by
  have elaboration := source.headerRead.originalElaboration source.fileValid source.outerValid source.first prior safe source.declarations
  obtain ⟨initChecks, initChecked, initDischarged⟩ := elaboration.obligations
  obtain ⟨stores, initialized, fit⟩ := elaboration.procedureInvocation source.headerRead
    (readStoredObjects_source source.declarations) source.headerValid source.parameters fitting
  let initial := closedRuntime (installInputs d.locals.control stores.frame (ScalarProcedures.inputTypes d.signature.formals) values) stores
  have inputFit : initial.Fits (procedurePrefixContext d.inputStart d.locals.control.scalarNames.length) localLayout []
      ((procedurePrefixContext d.inputStart d.locals.control.scalarNames.length).flow
        (procedurePrefixFacts d.inputStart d.locals.control.scalarNames.length)) := fit
  have priorValid := closedPrefix_valid safe
  obtain ⟨outputsChecked, outputs, sequential, outputsRan, outputsFit⟩ := source.outputAssignments safe inputFit
  let initializedFrame := OutputPrefix.installOutputs d.inputStart
    (d.outputs.map (OutputPrefix.Row.domain d.inputStart d.locals.control.scalarNames.length)) outputs initial
  have bodyFit : (initializedFrame.enterProcedure world).Fits d.context localLayout []
      (d.context.flow d.start.scan.facts) := by
    have entered := outputsFit.enterProcedure source.noNames permitted
    rw [d.entryFlow]
    exact ⟨entered.globals, entered.declared, entered.strings, entered.allowed, entered.effects⟩
  have emptyValid : StateSchema.Valid [] := by simp [StateSchema.Valid]
  obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := source.body.checked source.bodyReaders
  obtain ⟨final, bodyRan, finalFit, progress⟩ := source.body.executedWithEffects
    (env := procedureEnvironment prior earlier) (reference := emptyFrame) source.bodyReaders priorValid
    ⟨earlierValid, SharedEnvironment.empty_typed [], SharedEnvironment.empty_localOn.footprints,
      RoutineLibrary.empty_validProcedures []⟩
    source.bodyCalls emptyValid (localLayout_context d.context.analysis) bodyFit d.statements.localBinders
    (possibleOutput := after.scan.outputOnInvalid) (fun quiet => quiet)
  refine ⟨initChecks, bodyChecks, ⟨d.targets.map (outputValue final.shared.locals), final.effects⟩, initChecked, initDischarged,
    bodyChecked, ?_, ?_, ?_, finalFit.effects, ?_⟩
  · rw [discharged_append, outputsChecked, bodyDischarged]; rfl
  · rw [LocalProcedure.run, initialized]
    change (do
      let entered ← OutputPrefix.execute d.inputStart d.locals.control.scalarNames.length
        ((closedPrefix prior).bodies emptyFrame) localLayout OutputPrefix.Row.closedCell d.outputs initial
      let final ← ControlBlocks.Block.run d.context (procedureEnvironment prior earlier) localLayout (entered.enterProcedure world) d.statements
      pure (⟨d.targets.map (outputValue final.shared.locals), final.effects⟩ : ScalarProcedures.Return)) = _
    rw [sequential, outputsRan]
    change (do
      let final ← ControlBlocks.Block.run d.context (procedureEnvironment prior earlier) localLayout _ d.statements
      pure (⟨d.targets.map (outputValue final.shared.locals), final.effects⟩ : ScalarProcedures.Return)) = _
    rw [bodyRan]; rfl
  · have fit := outputValues_fit source.outputLayout finalFit.declared
    rw [LocalProcedure.targets, ScalarProcedures.outputTargets_types _ _ _ _ _ source.modes] at fit
    exact fit
  · change (ProcedureEffects.Summary.ofExit after.scan.outputOnInvalid after.scan.facts.path).Describes world.valid final.effects
    apply ProcedureEffects.Summary.ofExit_describes (valid := world.valid)
      (length := world.input.length) progress.extension
    have input : final.input = world.input := progress.input
    have validity : final.inputValid = world.valid := progress.inputValid
    rw [← validity, ← input]
    exact finalFit.allowed.1

/-- Static discharge is independent of whether the procedure is ever called. -/
theorem ProcedureAt.checked {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) {schema : StateSchema}
    (safe : prior.Valid schema) :
    ∃ initChecks bodyChecks,
      d.initializerChecks arguments header prior = some initChecks ∧
      (∀ check ∈ initChecks, check.InFragment) ∧
      d.bodyCheck prior = some ⟨d.context.flow after.scan.facts, bodyChecks⟩ ∧
      discharged (OutputPrefix.schemas d.inputStart d.locals.control.scalarNames.length
        ((closedPrefix prior).bodies emptyFrame) d.outputs ++ bodyChecks) = true := by
  have elaboration := source.headerRead.originalElaboration source.fileValid source.outerValid source.first prior safe source.declarations
  obtain ⟨initChecks, initChecked, initDischarged⟩ := elaboration.obligations
  obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := source.body.checked source.bodyReaders
  have compatible : let ctx := procedurePrefixContext d.inputStart d.locals.control.scalarNames.length
      ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount
        (procedurePrefixFacts d.inputStart d.locals.control.scalarNames.length) :=
    ScalarMetadata.initial_compatible ..
  have within : (procedurePrefixFacts d.inputStart d.locals.control.scalarNames.length).path.Bounded := by
    change (Predicate.initialFacts (procedurePrefixContext d.inputStart d.locals.control.scalarNames.length).hasArguments).Bounded
    cases (procedurePrefixContext d.inputStart d.locals.control.scalarNames.length).hasArguments with
    | false => exact Nat.zero_le _
    | true => exact PathFacts.Context.initial_bounded (Nat.le_refl _)
  have checks := source.outputs.checks source.outputReaders source.inputFirst source.inputValid.1 compatible within source.inputValid.arrays.1
  have prefixChecked : discharged (OutputPrefix.schemas d.inputStart d.locals.control.scalarNames.length
      ((closedPrefix prior).bodies emptyFrame) d.outputs) = true := by
    apply List.all_eq_true.mpr
    intro obligation member
    obtain ⟨row, present, contained⟩ := List.mem_flatMap.mp member
    exact List.all_eq_true.mp (checks row present).2.2.2 obligation contained
  refine ⟨initChecks, bodyChecks, initChecked, initDischarged, bodyChecked, ?_⟩
  rw [discharged_append, prefixChecked, bodyDischarged]; rfl

noncomputable def LocalProcedure.entry (d : LocalProcedure) (prior : Prefix)
    (earlier : ScalarProcedures.LocalTable) (after : ApplicationScan) : ScalarProcedures.LocalEntry :=
  ⟨d.signature, ProcedureEffects.ofMetadata after.completedEffects, d.run prior earlier⟩

noncomputable def LocalProcedure.append (d : LocalProcedure) (prior : Prefix)
    (earlier : ScalarProcedures.LocalTable) (after : ApplicationScan) : ScalarProcedures.LocalTable :=
  earlier.append (d.entry prior earlier after)

theorem ProcedureAt.append_valid {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) {schema : StateSchema}
    (safe : prior.Valid schema) (valid : earlier.Valid) :
    (d.append prior earlier after).Valid := by
  apply ScalarProcedures.LocalTable.append_valid valid
  intro world permitted inputs fitting
  obtain ⟨_, _, result, _, _, _, _, ran, fits⟩ := source.invocation safe valid permitted fitting
  exact ⟨result, ran, fits⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Ordinary
