module

public import Silver.ScalarInitializerParameterFrames
public import Silver.ScalarCallOutputPrefixExecution
public import Silver.ScalarProcedureLayout

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
open Predicate Compose Packages

private def bodyRanges (frame : ParserState) : Integer.Ranges :=
  ArrayBindings.viewRanges frame.arrayNames.names [] false
    (ScalarExpression.ranges (ScalarExpression.bodyEnvironment frame.scalarNames))

private theorem initialFlow (frame : ParserState) (count : Nat) :
    (procedurePrefixContext frame count).flow (procedurePrefixFacts frame count) =
      ⟨Predicate.initialFacts (decide (frame.dynamicFirst ≠ 0)), bodyRanges frame⟩ := by
  change (⟨_, ArrayBindings.viewRanges frame.arrayNames.names [] false
    (ActiveFlow.initial (ScalarExpression.bodyEnvironment frame.scalarNames) _).model.scalars⟩ : Flow) = _
  rw [ActiveFlow.initial_model]
  rfl

private structure OutputStep (before after : ParserState) (domain : ScalarType) : Prop where
  count : after.scalarNames.length = before.scalarNames.length + ScalarProcedures.integerCount [domain]
  capacity : after.scalarNames.length ≤ ArrayBindings.scalarLimit
  ranges : bodyRanges after = parameterRanges before.scalarNames.length [domain] (bodyRanges before)

private theorem StepAt.outputStep {file readFrame frame formal count catalog static lengths input final}
    (step : StepAt file readFrame frame formal count catalog static lengths input final)
    (output : formal.mode = .output) (capacity : frame.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    OutputStep frame final ((Row.mk frame formal input).domain readFrame count) := by
  let next := {frame with position := fixedAfter file.prefixBytes input.after ";" false}
  have accepted : (appendProcedureParameter next formal).position ≠ 0 := step.installed ▸ step.accepted
  have scalar := appendProcedureParameter_writable_type (show formal.mode ≠ .input by rw [output]; decide) accepted
  cases kind : formal.kind with
  | integer =>
    have room : frame.scalarNames.length ≠ ScalarExpression.maxBindings := by
      intro full
      simp [appendProcedureParameter, scalar, kind, next, full, invalidState] at accepted
    have low : frame.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit := by
      change frame.scalarNames.length ≠ ArrayBindings.scalarLimit at room; omega
    have installed : final = {next with scalarNames := frame.scalarNames ++ [procedureIntegerBinding formal]} := by
      rw [step.installed]; simp [appendProcedureParameter, scalar, kind, room, next, procedureIntegerBinding]
    have dom : (Row.mk frame formal input).domain readFrame count = .integer formal.bounds := by
      simp [Row.domain, formalType, procedurePrefixFormal, procedureInputFormal, scalar, kind]
    rw [installed, dom]
    refine ⟨by simp [ScalarProcedures.integerCount], by simpa using low, ?_⟩
    simp only [bodyRanges, next, ScalarExpression.bodyEnvironment, List.map_append, List.map_singleton,
      ScalarExpression.ranges_append, List.length_map, parameterRanges]
    change ArrayBindings.viewRanges frame.arrayNames.names [] false (Integer.put _ (frame.scalarNames.length + 1)
      (some (ScalarExpression.bodyBinding (procedureIntegerBinding formal)).bounds)) = _
    rw [ArrayBindings.viewRanges_put _ _ _ _ low]
    simp [ScalarExpression.bodyBinding, procedureIntegerBinding]
  | boolean =>
    have room : frame.booleanNames.length ≠ BooleanBindings.maxBindings := by
      intro full; simp [appendProcedureParameter, scalar, kind, next, full, invalidState] at accepted
    have dom : (Row.mk frame formal input).domain readFrame count = .boolean := by
      simp [Row.domain, formalType, procedurePrefixFormal, procedureInputFormal, scalar, kind]
    rw [step.installed, dom]
    simp only [appendProcedureParameter, scalar, ne_eq, not_true_eq_false, kind, reduceCtorEq, room, ↓reduceIte]
    exact ⟨by simp [ScalarProcedures.integerCount], capacity, rfl⟩

private theorem SourceAt.outputTables {file readFrame count catalog static lengths formals before rows after}
    (source : SourceAt file readFrame count catalog static lengths formals before rows after)
    (capacity : before.scalarNames.length ≤ ArrayBindings.scalarLimit) :
    bodyRanges after = parameterRanges before.scalarNames.length (rows.map (Row.domain readFrame count)) (bodyRanges before) := by
  induction source with
  | done => rfl
  | skip _ _ _ ih => exact ih capacity
  | @output formal rest frame input next rows final _ mode step _ ih =>
    have installed := step.outputStep mode capacity
    have ranges := ih installed.capacity
    rw [ranges, installed.ranges, installed.count, List.map_cons]
    cases (Row.mk frame formal input).domain readFrame count <;> simp [parameterRanges, ScalarProcedures.integerCount]

/-- The output tuple follows the out-only subsequence of the source header,
including when readable and writable formals are interleaved. -/
theorem SourceAt.outputDomains {file readFrame count catalog static lengths formals before rows after}
    (source : SourceAt file readFrame count catalog static lengths formals before rows after) :
    rows.map (Row.domain readFrame count) = ScalarProcedures.outTypes
      (formals.map (fun formal => ProcedureBindings.formalModel formal readFrame.arrayNames.types)) := by
  induction source with
  | done => rfl
  | @skip formal rest frame rows final _ mode _ ih =>
    cases m : formal.mode <;> first | contradiction | simpa only [List.map_cons, ProcedureBindings.formalModel,
      m, ProcedureBindings.modeModel, ScalarProcedures.outTypes] using ih
  | @output formal rest frame input next rows final _ mode _ _ ih =>
    simp only [List.map_cons, ProcedureBindings.formalModel, mode, ProcedureBindings.modeModel, ScalarProcedures.outTypes]
    rw [ih]; rfl

private theorem windowModels (pool : ProcedureBindings.Metadata) (types : ArrayBindings.TypeEnvironment) (first count : Nat) :
    ((List.range' first count).map (ProcedureBindings.parameter pool)).map (fun p => ProcedureBindings.formalModel p types) =
      ProcedureBindings.formalModels pool first count types := by
  induction count generalizing first with
  | zero => rfl
  | succ count ih => simp only [List.range'_succ, List.map_cons, ProcedureBindings.formalModels, ih]

theorem SourceAt.windowDomains {file frame count catalog static lengths rows final}
    (source : SourceAt file frame count catalog static lengths (formalWindow frame) frame rows final) :
    rows.map (Row.domain frame count) = ScalarProcedures.outTypes (Initializers.procedureFormals frame) := by
  rw [source.outputDomains, formalWindow, windowModels]; rfl

def installOutputs (frame : ParserState) (domains : List ScalarType) (values : List ScalarFunctions.Value) (s : Statements.Runtime) : Statements.Runtime :=
  {s with shared := {s.shared with locals := bindArguments frame.scalarNames.length frame.booleanNames.length domains values s.shared.locals}}

noncomputable def runOutputs (frame : ParserState) (count : Nat) (reached : Bodies) (rows : List Row)
    (s : Statements.Runtime) : Option Statements.Runtime := do
  let values ← evaluate frame count reached (s.state Initializers.localLayout) rows
  return installOutputs frame (rows.map (Row.domain frame count)) values s

/-- The procedure's output RHSs all evaluate in the fixed invocation state.
The initialized suffix then uses exactly these values and the native append
order in the final context supplied to the statements after the prefix. -/
theorem SourceAt.installed {file frame count catalog static lengths formals rows final}
    (source : SourceAt file frame count catalog static lengths formals frame rows final)
    (readers : let ctx := procedurePrefixContext frame count
      (reachedSource file ctx catalog ⟨0, 0⟩ (fun facts => ctx.flow facts) static lengths).Valid ctx (fun facts => ctx.flow facts) static)
    (started : file.first ≤ frame.position) (bounded : frame.position ≤ file.prefixBytes.length + 1)
    (valid : Expressions.ValidState file.prefixBytes frame)
    {reached : Bodies} (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ flow, body.Sound ((callerAt (procedurePrefixContext frame count)).Allows flow))
    {s : Statements.Runtime} {schema : StateSchema} (fit : s.Fits (procedurePrefixContext frame count) Initializers.localLayout schema
      ((procedurePrefixContext frame count).flow (procedurePrefixFacts frame count))) :
    discharged (schemas frame count static rows) = true ∧ ∃ values,
      evaluate frame count reached (s.state Initializers.localLayout) rows = some values ∧
      ArgumentsFit (ScalarProcedures.outTypes (formals.map (fun p => ProcedureBindings.formalModel p frame.arrayNames.types))) values ∧
      runOutputs frame count reached rows s = some (installOutputs frame (rows.map (Row.domain frame count)) values s) ∧
      (installOutputs frame (rows.map (Row.domain frame count)) values s).Fits (procedurePrefixContext final count)
        Initializers.localLayout schema ((procedurePrefixContext final count).flow (procedurePrefixFacts final count)) := by
  have allowed : (callerAt (procedurePrefixContext frame count)).Allows
      ((procedurePrefixContext frame count).flow (procedurePrefixFacts frame count)) (s.state Initializers.localLayout) :=
    ⟨trivial, fit.strings, s.effects.contains .reject, fit.allowed⟩
  have compatible : ScalarMetadata.OverlayCompatible (procedurePrefixContext frame count).scalarNames count (procedurePrefixFacts frame count) :=
    ScalarMetadata.initial_compatible ..
  have within : (procedurePrefixFacts frame count).path.Bounded := by
    change (Predicate.initialFacts (procedurePrefixContext frame count).hasArguments).Bounded
    cases (procedurePrefixContext frame count).hasArguments with
    | false => exact Nat.zero_le _
    | true => exact PathFacts.Context.initial_bounded (Nat.le_refl _)
  obtain ⟨checked, values, evaluated, contained⟩ := source.execution readers started bounded compatible within valid.arrays.1 same safe allowed
  have names := congrArg ParserState.names source.fields
  have arguments := congrArg ParserState.dynamicFirst source.fields
  have ranges := source.outputTables valid.2.2.2.2.2.1.1
  have fitting := bindArguments_fits contained frame.scalarNames.length frame.booleanNames.length s.shared.locals (bodyRanges frame) fit.declared
  rw [← ranges] at fitting
  refine ⟨checked, values, evaluated, source.outputDomains ▸ contained, ?_, ?_⟩
  · rw [runOutputs, evaluated]
    rfl
  · rw [initialFlow]
    refine ⟨fit.globals, fitting, ?_, ⟨?_, fitting⟩, fit.effects⟩
    · change Bindings.Fits final.names.shape _ _; rw [names]; exact fit.strings
    · change (Predicate.initialFacts (decide (final.dynamicFirst ≠ 0))).Allows _ _ _
      rw [arguments]; exact fit.allowed.1

private theorem parameterTargetRange (i b : Nat) (formals : List ScalarProcedures.Formal) (analysis : Integer.Analysis) :
    ∀ id bounds, Target.integer id bounds ∈ ScalarProcedures.parameterTargets i b formals →
      (ScalarProcedures.parameterAnalysis i formals analysis).declared id = some bounds := by
  induction formals generalizing i b analysis with
  | nil => simp [ScalarProcedures.parameterTargets]
  | cons formal tail ih =>
    rcases formal with ⟨mode, domain⟩
    cases domain with
    | array _ => exact ih i b analysis
    | boolean =>
      intro id bounds present
      rcases List.mem_cons.mp present with impossible | later
      · contradiction
      · exact ih i (b + 1) analysis id bounds later
    | integer declared =>
      intro id bounds present
      rcases List.mem_cons.mp present with first | later
      · cases first
        rw [ScalarProcedures.parameterAnalysis, ScalarProcedures.parameterAnalysis_preserves (Nat.le_refl _)]
        simp only [Integer.put, ↓reduceIte]
      · exact ih (i + 1) b _ id bounds later

/-- Integer copy-back follows the original formal order. An in-out value lies
in the readable-input group, while an out-only value lies in the subsequent
output group; both have their source-declared subtype at the final body cursor. -/
theorem SourceAt.outputTargetRange {file locals bound position catalog static lengths rows final}
    (inputs : ProcedureInputFramesAt locals (procedureFormalStart locals) bound)
    (outputs : SourceAt file {bound with position} locals.scalarNames.length catalog static lengths
      (formalWindow bound) {bound with position} rows final)
    (valid : Expressions.ValidState file.prefixBytes locals)
    {id bounds} (member : Target.integer id bounds ∈ ScalarProcedures.outputTargets locals.scalarNames.length
      locals.booleanNames.length bound.scalarNames.length bound.booleanNames.length (Initializers.procedureFormals locals)) :
    (procedurePrefixContext final locals.scalarNames.length).analysis.declared id = some bounds := by
  have first := procedureFormalStart_positive locals
  let fs := Initializers.procedureFormals locals
  let count := locals.scalarNames.length
  have same : Initializers.procedureFormals bound = fs := by
    have fields := congrArg Initializers.procedureFormals inputs.fields
    exact fields
  have order := outputs.windowDomains.trans (congrArg ScalarProcedures.outTypes same)
  have layout := outputs.outputTables (inputs.valid valid first).2.2.2.2.2.1.1
  rw [order] at layout
  have full : (procedurePrefixContext final count).analysis.declared =
      (ScalarProcedures.parameterAnalysis bound.scalarNames.length (ScalarProcedures.outFormals fs)
        (procedurePrefixContext bound count).analysis).declared := by
    rw [ScalarProcedures.parameterAnalysis_declared, ScalarProcedures.outFormals_domains]
    exact layout
  rw [full]
  rcases ScalarProcedures.outputTargets_members _ _ _ _ _ _ member with input | output
  · have within := ScalarProcedures.parameterTargets_within _ _ _ _ input
    change id ≤ locals.scalarNames.length + ScalarProcedures.integerCount
      ((ScalarProcedures.inputFormals fs).map ScalarProcedures.Formal.domain) at within
    rw [ScalarProcedures.inputFormals_domains] at within
    have low : id ≤ bound.scalarNames.length := inputs.lengths.1.symm ▸ within
    rw [ScalarProcedures.parameterAnalysis_preserves low]
    have boundAnalysis := inputs.arrayAnalysis valid first count (Nat.le_refl _)
    change (ArrayViews.analysis bound.arrayNames.names (functionScalarAnalysis bound count)).declared id = some bounds
    rw [boundAnalysis]
    exact parameterTargetRange _ _ _ _ id bounds input
  · exact parameterTargetRange _ _ _ _ id bounds output

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
