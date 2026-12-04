module

public import Silver.ScalarInitializerClosedRoutineCalls
public import Silver.ScalarInitializerMainCatalog
public import Silver.ProcedureDeclarationTraversalModel

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainWalk

theorem procedureHeaderAdvances {text : Source} {outer : ParserState} {arguments : Bool}
    (allowed : ¬procedureHeaderRejected text outer arguments)
    (parameters : (procedureHeaderParameters text outer arguments).position ≠ 0)
    (bodyStart : (procedureHeaderFrame text outer arguments).position ≠ 0) :
    outer.position < (procedureHeaderFrame text outer arguments).position := by
  let keyword := fixedAfter text outer.position "procedure" true
  let first := procedureNameFirst text outer
  let last := procedureNameAfter text outer
  let initial := procedureHeaderInitial text outer
  let h := procedureHeaderParameters text outer arguments
  simp only [procedureHeaderRejected, not_or, Bool.not_eq_true'] at allowed
  have token : outer.position < keyword ∧ keyword ≤ text.length + 1 := ApplicationPackageObjectRows.fixed_window (by decide) allowed.1
  have nameStarts : keyword ≤ first := (ScalarExpression.skip_bounds text keyword token.2).1
  have name : first < last := (newNameAllowed_span text outer first last arguments (Bool.eq_true_of_ne_false allowed.2.2.1)).2
  have formals : last ≤ h.position := by
    by_cases bare : procedureHeaderOpen text outer = 0
    · simp only [h, procedureHeaderParameters, bare, ite_true, procedureHeaderInitial, last, Nat.le_refl]
    · have openPos : last < procedureHeaderOpen text outer :=
        (ApplicationPackageObjectRows.fixed_window (spelling := "(") (word := false) (by decide) bare).1
      have selected : h = procedureParametersAt text initial arguments := ite_eq_right bare
      have present : (procedureParametersAt text initial arguments).position ≠ 0 := selected ▸ parameters
      have forward := (ProcedureDeclarationNative.parameters_forward text initial arguments).resolve_left present
      have start : initial.position = procedureHeaderOpen text outer := ite_eq_right bare
      rw [start] at forward
      exact selected.symm ▸ Nat.le_of_lt (Nat.lt_trans openPos forward)
  have body : h.position < (procedureHeaderFrame text outer arguments).position :=
    (ApplicationPackageObjectRows.fixed_window (spelling := "is") (word := true) (by decide) bodyStart).1
  omega

/-- The positive function wrapper reaches its locals, bound formals, statement
result and return result before checking the written end name and semicolon. -/
theorem ordinaryStages {calls : FunctionBodyNative.Calls} {text outer frame first after mark arguments}
    (ordinary : fixedAfter text frame.position "(" false = 0)
    (success : (FunctionBodyNative.run calls text outer frame first after mark arguments).position ≠ 0) :
    let catalog := localCatalog frame
    let locals := calls.locals text frame arguments catalog
    let bound := parameterFrame text locals
    let ctx := procedurePrefixContext bound locals.scalarNames.length
    let start := {bound with position := fixedAfter text bound.position "begin" true}
    let scan := calls.body text ctx (bodyOf ⟨start, false, false⟩) .returnOnly catalog {}
    locals.position ≠ 0 ∧ bound.position ≠ 0 ∧ scan.position ≠ 0 ∧ (calls.returned text ctx scan mark catalog).after ≠ 0 := by
  obtain ⟨localPos, bound, allowed, _, _⟩ := FunctionBodyNative.ordinary_installed ordinary success
  dsimp only at localPos bound allowed ⊢
  simp only [FunctionBodyNative.Frame.initial, ordinary, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte] at localPos bound allowed
  simp only [FunctionBodyNative.OrdinaryResult.rejected, Bool.or_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false'] at allowed
  exact ⟨localPos, bound, allowed.1.1.1.1, allowed.1.1.1.2⟩

/-- The same accepted native declaration supplies the concrete initializer
rows, bound parameter frame and positive statement and terminal return calls. -/
theorem functionFrame {p : MainWalk.Program} {s : MainWalk.Cursor} (valid : p.file.Valid)
    (outer : Expressions.ValidState p.file.prefixBytes s.parser) (start : p.file.first ≤ s.parser.position)
    (safe : s.functions.Valid p.context.schema) (table : s.functions.Matches s.parser)
    (physical : p.function.locals = locals p.file)
    (ordinary : fixedAfter p.file.prefixBytes (functionHeaderFrame p.file.prefixBytes s.parser p.arguments).position "(" false = 0)
    (success : (FunctionBodyNative.declaration p.function p.file.prefixBytes s.parser p.arguments).position ≠ 0) :
    let h := functionHeaderFrame p.file.prefixBytes s.parser p.arguments
    let cat := localCatalog h
    let scope := closedObjectScope h false s.functions
    ∃ rows : StoredBlock,
      readStoredObjects .closedLocal p.file p.arguments closedContext scope (storedReaders p.file closedContext scope) h emptyFacts = some rows ∧
      p.function.locals p.file.prefixBytes h p.arguments cat = rows.control ∧
      p.file.first ≤ h.position ∧
      let bound := parameterFrame p.file.prefixBytes rows.control
      let c := procedurePrefixContext bound rows.control.scalarNames.length
      let entry := {bound with position := fixedAfter p.file.prefixBytes bound.position "begin" true}
      let body := p.function.body p.file.prefixBytes c (bodyOf ⟨entry, false, false⟩) .returnOnly cat {}
      ParameterFramesAt rows.control rows.control.firstParameter bound ∧ body.position ≠ 0 ∧
        (p.function.returned p.file.prefixBytes c body (functionHeaderResult p.file.prefixBytes s.parser p.arguments) cat).after ≠ 0 := by
  let h := functionHeaderFrame p.file.prefixBytes s.parser p.arguments
  obtain ⟨header, body⟩ := FunctionBodyNative.declaration_header outer success
  obtain ⟨allowed, parameters, result, began, _⟩ := FunctionBodyNative.declaration_stages success
  have first : p.file.first ≤ h.position := Nat.le_trans start (Nat.le_of_lt (localHeader_advances_of_parts outer allowed parameters result began))
  obtain ⟨localPos, boundPos, bodyPos, returnPos⟩ := ordinaryStages ordinary body
  have loc : (locals p.file p.file.prefixBytes h p.arguments (localCatalog h)).position ≠ 0 := physical ▸ localPos
  obtain ⟨rows, read, recovered, _⟩ := locals_original (ClosedHeaderAt.function parameters) valid outer first s.functions safe
    (functionHeader_matches table header) loc
  have eq : p.function.locals p.file.prefixBytes h p.arguments (localCatalog h) = rows.control := physical ▸ recovered
  dsimp only at boundPos bodyPos returnPos ⊢
  rw [eq] at boundPos bodyPos returnPos
  exact ⟨rows, read, eq, first, parameterFrames_reading boundPos, bodyPos, returnPos⟩

/-- A bare header skips the formal reader. Its zero sentinel selects the end of
the existing pool, including when earlier routines have already used formals. -/
theorem bindInputs_reading {text : Source} {header locals : ParserState}
    (sameFirst : locals.firstProcedureParameter = header.firstProcedureParameter)
    (localPos : locals.position ≠ 0)
    (boundPos : (ProcedureBodyNative.bindInputs text header locals).position ≠ 0) :
    ProcedureInputFramesAt locals (procedureFormalStart locals) (ProcedureBodyNative.bindInputs text header locals) := by
  by_cases bare : procedureFormalCount header = 0
  · rw [ProcedureBodyNative.bindInputs, ite_eq_left bare]
    exact .bare localPos (sameFirst.trans ((procedureFormalCount_zero header).mp bare))
  · have first : locals.firstProcedureParameter ≠ 0 := fun zero =>
      bare ((procedureFormalCount_zero header).mpr (sameFirst.symm.trans zero))
    rw [ProcedureBodyNative.bindInputs, ite_eq_right bare] at boundPos ⊢
    rw [procedureFormalStart, ite_eq_right first]
    exact procedureInputFrames_reading boundPos

/-- The positive procedure declaration fixes its concrete locals, bound
inputs, output prefix and selected statement result at the original header. -/
theorem procedureFrame {p : MainWalk.Program} {s : MainWalk.Cursor} (valid : p.file.Valid)
    (outer : Expressions.ValidState p.file.prefixBytes s.parser) (start : p.file.first ≤ s.parser.position)
    (safe : s.functions.Valid p.context.schema) (table : s.functions.Matches s.parser)
    (physical : p.procedure.locals = locals p.file)
    (success : (ProcedureBodyNative.declaration p.procedure p.file.prefixBytes s.parser p.arguments).position ≠ 0) :
    let h := procedureHeaderFrame p.file.prefixBytes s.parser p.arguments
    let scope := closedObjectScope h true s.functions
    let raw := Ordinary.procedureReadings p.procedure p.file.prefixBytes s.parser p.arguments
    ∃ rows : StoredBlock,
      readStoredObjects .closedLocal p.file p.arguments closedContext scope (storedReaders p.file closedContext scope) h emptyFacts = some rows ∧
      raw.locals = rows.control ∧ p.file.first ≤ h.position ∧
      ProcedureInputFramesAt rows.control (procedureFormalStart rows.control) raw.bound ∧
      ProcedureBodyNative.prepareOutputs p.procedure p.file.prefixBytes h (Ordinary.procedureStart p.file.prefixBytes raw.bound) rows.control.scalarNames.length
        (ProcedureBodyNative.closedCatalog h) = raw.ready ∧
      raw.ready.position ≠ 0 ∧ raw.result.scan.position ≠ 0 := by
  let h := procedureHeaderFrame p.file.prefixBytes s.parser p.arguments
  let raw := Ordinary.procedureReadings p.procedure p.file.prefixBytes s.parser p.arguments
  have observed : Ordinary.ProcedureObservations p.procedure p.file.prefixBytes s.parser p.arguments
      raw.locals raw.bound raw.ready raw.result := rfl
  obtain ⟨outerHeader, _⟩ := ProcedureBodyNative.declaration_header outer success
  obtain ⟨allowed, parameters, began, _⟩ := ProcedureBodyNative.declaration_stages success
  have first := Nat.le_trans start (Nat.le_of_lt (procedureHeaderAdvances allowed parameters began))
  obtain ⟨localPos, boundPos, readyPos, bodyPos, _⟩ := observed.successfulEnding success
  obtain ⟨localRead, boundRead, outRead, _⟩ := observed.equations
  have localStart : (p.procedure.locals p.file.prefixBytes h p.arguments (ProcedureBodyNative.closedCatalog h)).position ≠ 0 := by
    rw [localRead]
    exact localPos
  rw [physical] at localStart localRead
  obtain ⟨rows, reading, recovered, _⟩ := locals_original (ClosedHeaderAt.procedure parameters) valid outer first s.functions safe
    (procedureHeader_matches table outerHeader) localStart
  have aligned : raw.locals = rows.control := localRead.symm.trans recovered
  rw [aligned] at boundRead outRead
  have parsed : ClosedHeaderAt p.file.prefixBytes s.parser p.arguments true h := .procedure parameters
  have fields := (parsed.bodyRanges (readStoredObjects_source reading)).fields
  have sameFirst : rows.control.firstProcedureParameter = h.firstProcedureParameter := by
    have kept := congrArg ParserState.firstProcedureParameter fields
    exact kept
  have inputs : ProcedureInputFramesAt rows.control (procedureFormalStart rows.control) raw.bound := by
    rw [← boundRead]
    exact bindInputs_reading sameFirst (aligned ▸ localPos) (boundRead.symm ▸ boundPos)
  exact ⟨rows, reading, aligned, first, inputs, outRead, readyPos, bodyPos⟩

end Silver.ScalarFunctions.Initializers.ClosedPhysical
