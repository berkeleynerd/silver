module

public import Silver.ScalarInitializerClosedStatementEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions

private theorem completed_position {region file arguments ctx s readers state before result}
    (source : StoredObjectsAt region file arguments ctx s readers state before result) : state.position ≤ result.control.position := by
  induction source with
  | done => exact Nat.le_refl _
  | @step prior priorFacts selected _ _ _ _ advanced _ ih =>
    have progress : prior.position ≤ (selected.val.control file prior (s.caller ctx priorFacts)).position := by
      unfold remainingAt at advanced
      omega
    exact Nat.le_trans progress ih

private theorem beginFrame {file : OriginalFile} {bound : ParserState} {count}
    (valid : Expressions.ValidState file.prefixBytes bound) (ready : ScalarMetadata.HeaderReady bound.scalarNames)
    (within : count ≤ bound.scalarNames.length) (names : bound.names = []) (closed : bound.dynamicFirst = 0)
    (started : file.first ≤ bound.position) (began : fixedAfter file.prefixBytes bound.position "begin" true ≠ 0) :
    StatementFrame file (Ordinary.procedureStart file.prefixBytes bound) count := by
  have step := ApplicationPackageObjectRows.fixed_window (by decide : 0 < "begin".toList.length) began
  exact ⟨Expressions.model_state_position_valid file.prefixBytes bound valid _ step.2, ready, within,
    names, closed, Nat.le_trans started (Nat.le_of_lt step.1)⟩

/-- For a function the actual empty closed header is followed by ordered
locals and the complete function parameter window before the begin token. -/
theorem functionStatementFrame {file : OriginalFile} {outer arguments scope readers rows}
    (header : FunctionHeaderReady file.prefixBytes outer arguments)
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments false (functionHeaderFrame file.prefixBytes outer arguments))
    (first : file.first ≤ (functionHeaderFrame file.prefixBytes outer arguments).position)
    (source : StoredObjectsAt .closedLocal file arguments closedContext scope readers
      (functionHeaderFrame file.prefixBytes outer arguments) emptyFacts rows)
    (parameters : let bound := parameterFrame file.prefixBytes rows.control
      ParameterFramesAt rows.control rows.control.firstParameter bound) :
    let bound := parameterFrame file.prefixBytes rows.control
    StatementFrame file (Ordinary.procedureStart file.prefixBytes bound) rows.control.scalarNames.length := by
  let h := functionHeaderFrame file.prefixBytes outer arguments
  let bound := parameterFrame file.prefixBytes rows.control
  have fields := (parsed.bodyRanges source).fields
  have localValid := source.closedValid header.valid (parsed.emptyObjects.1 ▸ ScalarMetadata.headerReady_empty)
  have positive : 0 < rows.control.firstParameter := by rw [fields]; exact header.firstPositive
  have position : bound.position = rows.control.position := by
    have kept := congrArg ParserState.position parameters.fields
    exact kept
  have boundPos : bound.position ≠ 0 := position ▸ source.beginToken.1
  apply beginFrame (bound := bound) (parameterFrameModel_valid _ localValid.1 positive)
    (parameterFrameModel_headerReady _ localValid.1 positive localValid.2) (parameterFrameModel_scalar_count boundPos)
  · exact (congrArg ParserState.names parameters.fields).trans ((congrArg ParserState.names fields).trans parsed.emptyObjects.2.2.1)
  · exact (congrArg ParserState.dynamicFirst parameters.fields).trans ((congrArg ParserState.dynamicFirst fields).trans parsed.emptyObjects.2.2.2)
  · rw [position]
    exact Nat.le_trans first (completed_position source)
  · rw [position]
    exact source.beginToken.2

/-- Procedure_Input_Frame binds the positive original suffix and skips
out formals. The fixed read frame for their assignments starts after begin. -/
theorem procedureStatementFrame {file : OriginalFile} {outer arguments scope readers rows bound}
    (header : ProcedureHeaderReady file.prefixBytes outer arguments)
    (parsed : ClosedHeaderAt file.prefixBytes outer arguments true (procedureHeaderFrame file.prefixBytes outer arguments))
    (first : file.first ≤ (procedureHeaderFrame file.prefixBytes outer arguments).position)
    (source : StoredObjectsAt .closedLocal file arguments closedContext scope readers
      (procedureHeaderFrame file.prefixBytes outer arguments) emptyFacts rows)
    (parameters : ProcedureInputFramesAt rows.control rows.control.firstProcedureParameter bound) :
    StatementFrame file (Ordinary.procedureStart file.prefixBytes bound) rows.control.scalarNames.length := by
  have fields := (parsed.bodyRanges source).fields
  have localValid := source.closedValid header.valid (parsed.emptyObjects.1 ▸ ScalarMetadata.headerReady_empty)
  have positive : 0 < rows.control.firstProcedureParameter := by rw [fields]; exact header.firstPositive
  have position : bound.position = rows.control.position := by
    have kept := congrArg ParserState.position parameters.fields
    exact kept
  have count : rows.control.scalarNames.length ≤ bound.scalarNames.length := by
    rw [parameters.lengths.1]
    exact Nat.le_add_right _ _
  apply beginFrame (parameters.valid localValid.1 positive) (parameters.headerReady localValid.1 positive localValid.2) count
  · exact (congrArg ParserState.names parameters.fields).trans ((congrArg ParserState.names fields).trans parsed.emptyObjects.2.2.1)
  · exact (congrArg ParserState.dynamicFirst parameters.fields).trans ((congrArg ParserState.dynamicFirst fields).trans parsed.emptyObjects.2.2.2)
  · rw [position]
    exact Nat.le_trans first (completed_position source)
  · rw [position]
    exact source.beginToken.2

end Silver.ScalarFunctions.Initializers.ClosedPhysical
