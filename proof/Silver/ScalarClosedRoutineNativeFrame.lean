module

public import Silver.ScalarInitializerClosedOutputFrames
public import Silver.ScalarCallLocalProcedure
public import Silver.FunctionDeclarationBodyDomains

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions

/-- The original closed frame supplies every native context field and the
complete initial flow, including the immutable formal suffix. -/
theorem StatementFrame.native {file state count} (frame : StatementFrame file state count)
    (assigned : Bool) (procedureEffects : Bool := false) :
    let ctx := {procedurePrefixContext state count with procedureEffects := procedureEffects}
    Predicate.Native.ValidContext file.prefixBytes (nativeContext ctx) ∧
      Predicate.Native.ValidFlow (nativeContext ctx)
        (bodyFor ⟨state, assigned, false⟩ procedureEffects).facts := by
  have bounds : NamesBoundsValid state.names := by rw [frame.names]; exact namesBoundsValid_empty
  constructor
  · exact ⟨frame.valid.2.1, Or.inl ⟨rfl, rfl⟩,
      ScalarExpression.bodyEnvironment_valid frame.valid.2.2.2.2.2.1,
      functionFrame_contextReady count frame.valid frame.scalars frame.countBound,
      frame.valid.arrays.1, frame.valid.booleans, Or.inl ⟨rfl, rfl⟩, bounds, frame.valid.unit⟩
  · refine ⟨?_, functionFrame_flowReady count frame.valid frame.scalars _⟩
    change (Predicate.initialFacts (decide (state.dynamicFirst ≠ 0) || procedureEffects)).Bounded
    rw [frame.noArgument]
    cases procedureEffects with
    | false => exact Nat.zero_le _
    | true => exact PathFacts.Context.initial_bounded (Nat.le_refl _)

/-- Output initializers read the pure prefix flow before procedure statements
start recording effects. -/
theorem StatementFrame.prefixFlow {file state count} (frame : StatementFrame file state count) :
    Predicate.Native.ValidFlow (nativeContext (procedurePrefixContext state count))
      (procedurePrefixFacts state count) := by
  simpa only [procedurePrefixFacts, procedurePrefixContext, contextOf, contextFor, bodyFor, Bool.or_false]
    using (frame.native false).2

private theorem parameterFrameFacts {text frame index final}
    (source : ParameterFramesAt frame index final) (valid : Expressions.ValidState text frame)
    (positive : 0 < index) (ready : ScalarMetadata.HeaderReady frame.scalarNames) :
    Expressions.ValidState text final ∧ ScalarMetadata.HeaderReady final.scalarNames ∧
      frame.scalarNames.length ≤ final.scalarNames.length := by
  induction source with
  | done => exact ⟨valid, ready, Nat.le_refl _⟩
  | @next before final index _ inside accepted _ _ ih =>
    have typed := valid.functions.2.2.1 _ (FunctionBindings.parameter_mem positive inside)
    obtain ⟨finalValid, finalReady, grows⟩ := ih (appendParameter_valid valid typed) (by omega)
      (appendParameter_headerReady ready typed.2.2.1)
    exact ⟨finalValid, finalReady,
      Nat.le_trans ((appendParameter_scalar_count_or_rejected before _).resolve_left accepted) grows⟩

private theorem storedPosition {region file arguments ctx scope readers state facts result}
    (source : StoredObjectsAt region file arguments ctx scope readers state facts result) :
    state.position ≤ result.control.position := by
  induction source with
  | done => exact Nat.le_refl _
  | @step prior priorFacts selected _ _ _ _ advanced _ ih =>
    have progress : prior.position ≤ (selected.val.control file prior (scope.caller ctx priorFacts)).position := by
      unfold remainingAt at advanced
      omega
    exact Nat.le_trans progress ih

/-- Recover the existing statement frame directly from the retained source
rows and formal installation; no native validity premise is added. -/
theorem _root_.Silver.ScalarFunctions.Occurrence.Mixed.Ordinary.LocalAt.statementFrame {d outer arguments prior header lengths after}
    (source : Ordinary.LocalAt d outer arguments prior header lengths after) :
    StatementFrame d.file (Ordinary.procedureStart d.file.prefixBytes d.bound) d.locals.control.scalarNames.length := by
  have rows := readStoredObjects_source source.declarations
  have fields := (source.headerRead.bodyRanges rows).fields
  have locals := rows.closedValid source.headerValid
    (source.headerRead.emptyObjects.1 ▸ ScalarMetadata.headerReady_empty)
  have first : 0 < d.locals.control.firstParameter :=
    (congrArg ParserState.firstParameter fields).symm ▸ source.firstFormal
  obtain ⟨valid, ready, count⟩ := parameterFrameFacts source.parameters locals.1 first locals.2
  have position : d.bound.position = d.locals.control.position := by
    have kept := congrArg ParserState.position source.parameters.fields
    exact kept
  have began : fixedAfter d.file.prefixBytes d.bound.position "begin" true ≠ 0 := position ▸ rows.beginToken.2
  have window := ApplicationPackageObjectRows.fixed_window (by decide : 0 < "begin".toList.length) began
  refine ⟨Expressions.model_state_position_valid d.file.prefixBytes d.bound valid _ window.2, ready, count, ?_, ?_, ?_⟩
  · exact (congrArg ParserState.names source.parameters.fields).trans
      ((congrArg ParserState.names fields).trans source.headerRead.emptyObjects.2.2.1)
  · exact (congrArg ParserState.dynamicFirst source.parameters.fields).trans
      ((congrArg ParserState.dynamicFirst fields).trans source.headerRead.emptyObjects.2.2.2)
  · exact Nat.le_trans (position ▸ Nat.le_trans source.first (storedPosition rows)) (Nat.le_of_lt window.1)

theorem _root_.Silver.ScalarFunctions.Occurrence.Mixed.Ordinary.LocalAt.nativeFrame {d outer arguments prior header lengths after}
    (source : Ordinary.LocalAt d outer arguments prior header lengths after) :
    Predicate.Native.ValidContext d.file.prefixBytes (nativeContext d.context) ∧
      Predicate.Native.ValidFlow (nativeContext d.context) d.start.scan.facts :=
  source.statementFrame.native false

/-- Procedure inputs form the fixed read frame. The original ordered output
prefix then extends that frame before the statement scanner starts. -/
theorem _root_.Silver.ScalarFunctions.Occurrence.Mixed.Ordinary.ProcedureAt.inputStatementFrame {d outer arguments prior earlier header lengths after}
    (source : Ordinary.ProcedureAt d outer arguments prior earlier header lengths after) :
    StatementFrame d.file d.inputStart d.locals.control.scalarNames.length := by
  have rows := readStoredObjects_source source.declarations
  have fields := (source.headerRead.bodyRanges rows).fields
  have locals := rows.closedValid source.headerValid
    (source.headerRead.emptyObjects.1 ▸ ScalarMetadata.headerReady_empty)
  have first := procedureFormalStart_positive d.locals.control
  have ready := source.parameters.headerReady locals.1 first locals.2
  have count : d.locals.control.scalarNames.length ≤ d.bound.scalarNames.length := by
    rw [source.parameters.lengths.1]
    exact Nat.le_add_right _ _
  refine ⟨source.inputValid, ready, count, ?_, ?_, source.inputFirst⟩
  · exact (congrArg ParserState.names source.parameters.fields).trans
      ((congrArg ParserState.names fields).trans source.headerRead.emptyObjects.2.2.1)
  · exact (congrArg ParserState.dynamicFirst source.parameters.fields).trans
      ((congrArg ParserState.dynamicFirst fields).trans source.headerRead.emptyObjects.2.2.2)

theorem _root_.Silver.ScalarFunctions.Occurrence.Mixed.Ordinary.ProcedureAt.statementFrame {d outer arguments prior earlier header lengths after}
    (source : Ordinary.ProcedureAt d outer arguments prior earlier header lengths after) :
    StatementFrame d.file d.ready d.locals.control.scalarNames.length := by
  exact outputFrame source.outputs source.inputStatementFrame

theorem _root_.Silver.ScalarFunctions.Occurrence.Mixed.Ordinary.ProcedureAt.nativeFrame {d outer arguments prior earlier header lengths after}
    (source : Ordinary.ProcedureAt d outer arguments prior earlier header lengths after) :
    Predicate.Native.ValidContext d.file.prefixBytes (nativeContext d.context) ∧
      Predicate.Native.ValidFlow (nativeContext d.context) d.start.scan.facts :=
  source.statementFrame.native _ true

end Silver.ScalarFunctions.Initializers.ClosedPhysical
