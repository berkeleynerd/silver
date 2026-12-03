module

public import Silver.ScalarOutputPrefixReadSource
public import Silver.ScalarInitializerOutputBindings

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
open Predicate Compose Packages Initializers

/-- The matched scalar formal is appended to the corresponding native name
table immediately after this row. Its new one-based slot is the write address. -/
def Row.closedCell (row : Row) : Cell :=
  match row.formal.kind with
  | .integer => .integer (row.frame.scalarNames.length + 1)
  | .boolean => .boolean (row.frame.booleanNames.length + 1)

private inductive Slots (readFrame : ParserState) (count : Nat) : Nat → Nat → List Row → Prop where
  | nil {i b} : Slots readFrame count i b []
  | integer {i b row rows bounds} : row.domain readFrame count = .integer bounds →
      row.closedCell = .integer (i + 1) → i < ArrayBindings.scalarLimit →
      Slots readFrame count (i + 1) b rows → Slots readFrame count i b (row :: rows)
  | boolean {i b row rows} : row.domain readFrame count = .boolean →
      row.closedCell = .boolean (b + 1) → b < BooleanBindings.maxBindings →
      Slots readFrame count i (b + 1) rows → Slots readFrame count i b (row :: rows)

private theorem SourceAt.slots {file readFrame count catalog bodies lengths formals frame rows final}
    (source : SourceAt file readFrame count catalog bodies lengths formals frame rows final)
    (ic : frame.scalarNames.length ≤ ArrayBindings.scalarLimit) (bc : frame.booleanNames.length ≤ BooleanBindings.maxBindings) :
    Slots readFrame count frame.scalarNames.length frame.booleanNames.length rows := by
  induction source with
  | done => exact .nil
  | skip _ _ _ ih => exact ih ic bc
  | @output formal rest frame input next rows final _ mode step _ ih =>
    let advanced := {frame with position := fixedAfter file.prefixBytes input.after ";" false}
    have accepted : (appendProcedureParameter advanced formal).position ≠ 0 := step.installed ▸ step.accepted
    have scalar := appendProcedureParameter_writable_type (show formal.mode ≠ .input by rw [mode]; decide) accepted
    cases kind : formal.kind with
    | integer =>
      have space : frame.scalarNames.length ≠ ScalarExpression.maxBindings := by
        intro full
        simp [appendProcedureParameter, scalar, kind, advanced, full, invalidState] at accepted
      have room : frame.scalarNames.length < ArrayBindings.scalarLimit := Nat.lt_of_le_of_ne ic space
      have tables := step.installed
      simp only [appendProcedureParameter, scalar, ne_eq, not_true_eq_false, kind, ↓reduceIte, space] at tables
      rw [tables] at ih
      simp only [List.length_append, List.length_singleton] at ih
      exact .integer (bounds := formal.bounds) (by simp [Row.domain, formalType, procedurePrefixFormal, procedureInputFormal, scalar, kind])
        (by simp [Row.closedCell, kind]) room (ih room bc)
    | boolean =>
      have space : frame.booleanNames.length ≠ BooleanBindings.maxBindings := by
        intro full
        simp [appendProcedureParameter, scalar, kind, advanced, full, invalidState] at accepted
      have room := Nat.lt_of_le_of_ne bc space
      have tables := step.installed
      simp only [appendProcedureParameter, scalar, ne_eq, not_true_eq_false, kind, reduceCtorEq, ↓reduceIte, space] at tables
      rw [tables] at ih
      simp only [List.length_append, List.length_singleton] at ih
      exact .boolean (by simp [Row.domain, formalType, procedurePrefixFormal, procedureInputFormal, scalar, kind])
        (by simp [Row.closedCell, kind]) room (ih ic room)

private def Outside (i b : Nat) : Cell → Prop
  | .integer slot => i < slot ∧ slot ≤ ArrayBindings.scalarLimit
  | .boolean slot => b < slot ∧ slot ≤ BooleanBindings.maxBindings

private theorem Slots.outside {frame count i b rows} (slots : Slots frame count i b rows) (fi fb : Nat)
    (integers : fi ≤ i) (booleans : fb ≤ b) (row : Row) (member : row ∈ rows) : Outside fi fb row.closedCell := by
  induction slots with
  | nil => contradiction
  | integer _ cell cap _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · rw [cell]; exact ⟨by omega, cap⟩
    · exact ih (by omega) booleans later
  | boolean _ cell cap _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · rw [cell]; exact ⟨by omega, cap⟩
    · exact ih integers (by omega) later

private theorem writeAgreement {frame : ParserState} {cell : Cell}
    (outside : Outside frame.scalarNames.length frame.booleanNames.length cell) (count : Nat)
    (s : Statements.Runtime) (value : ScalarFunctions.Value) : Scope.Agreement (procedurePrefixContext frame count)
      ((writeLocal s cell value).state localLayout) (s.state localLayout) := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · intro i visible
    change i ≤ (ScalarExpression.bodyEnvironment frame.scalarNames).length ∨ ArrayBindings.scalarLimit < i at visible
    simp only [ScalarExpression.bodyEnvironment, List.length_map] at visible
    cases cell with
    | integer slot =>
      have ne : i ≠ slot := by obtain ⟨_, _⟩ := outside; omega
      cases value <;> simp [Statements.Runtime.state, writeLocal, SharedState.view, localLayout, SharedState.integer,
        SharedState.write, writeCell, Integer.put, ne]
    | boolean => cases value <;> rfl
  · intro i visible
    change i ≤ frame.booleanNames.length ∨ BooleanBindings.maxBindings < i at visible
    cases cell with
    | boolean slot =>
      have ne : i ≠ slot := by obtain ⟨_, _⟩ := outside; omega
      cases value <;> simp [Statements.Runtime.state, writeLocal, SharedState.view, localLayout, SharedState.boolean,
        SharedState.write, writeCell, Boolean.put, ne]
    | integer => cases value <;> rfl

private theorem Slots.install_eq {frame count i b rows} (slots : Slots frame count i b rows)
    (s : Statements.Runtime) {values} (fit : ArgumentsFit (rows.map (Row.domain frame count)) values) :
    install Row.closedCell rows values s =
      {s with shared := {s.shared with locals := bindArguments i b (rows.map (Row.domain frame count)) values s.shared.locals}} := by
  induction slots generalizing s values with
  | nil => cases values <;> rfl
  | integer domain target _ _ ih =>
    cases values with
    | nil => exact False.elim fit
    | cons value vs =>
      simp only [List.map_cons, domain, ArgumentsFit] at fit
      cases value with
      | boolean | array => exact False.elim fit.1
      | integer x =>
        simp only [install, List.map_cons, domain, target, bindArguments]
        exact ih _ fit.2
  | boolean domain target _ _ ih =>
    cases values with
    | nil => exact False.elim fit
    | cons value vs =>
      simp only [List.map_cons, domain, ArgumentsFit] at fit
      cases value with
      | integer | array => exact False.elim fit.1
      | boolean x =>
        simp only [install, List.map_cons, domain, target, bindArguments]
        exact ih _ fit.2

private theorem SourceAt.inScope {file readFrame count catalog bodies lengths formals frame rows final}
    (source : SourceAt file readFrame count catalog bodies lengths formals frame rows final)
    (pureFrame : readFrame.pure = true)
    (original : lengths = initializerLengths file.prefixBytes (procedurePrefixContext readFrame count)) :
    ∀ row ∈ rows, Scope.Input (procedurePrefixContext readFrame count) row.input.value := by
  subst lengths
  induction source with
  | done => simp
  | skip _ _ _ ih => exact ih
  | @output formal rest before input next rows final _ _ step _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · exact Scope.readInput_in (file := file) (ctx := procedurePrefixContext readFrame count)
        (catalog := catalog) (facts := procedurePrefixFacts readFrame count) (bodies := bodies)
        (formal := procedurePrefixFormal formal) (p := inputStart file.prefixBytes before) pureFrame
        (fixedAfter_result_bound _ _ ":=" false (by decide)) step.read
    · exact ih row later

/-- The source-derived slot sequence and operand readings identify the
complete runtime after the last assignment with the checked frozen entry. -/
theorem SourceAt.sequential_eq {file frame count catalog static lengths formals rows final}
    (source : SourceAt file frame count catalog static lengths formals frame rows final)
    (valid : Expressions.ValidState file.prefixBytes frame) (pureFrame : frame.pure = true)
    (original : lengths = initializerLengths file.prefixBytes (procedurePrefixContext frame count))
    {bodies : Bodies} (independent : ∀ id b, bodies id = some b → ExpressionFunctions.CallerIndependent b)
    {s values} (read : evaluate frame count bodies (s.state localLayout) rows = some values)
    (fit : ArgumentsFit (rows.map (Row.domain frame count)) values) :
    execute frame count bodies localLayout Row.closedCell rows s = runOutputs frame count bodies rows s := by
  have slots := source.slots valid.2.2.2.2.2.1.1 valid.booleans.1
  rw [execute_eq_evaluate]
  · simp only [runOutputs, read, Option.map_some]
    exact congrArg some (slots.install_eq s fit)
  · intro written member rhs present runtime value
    exact Scope.row_agrees (writeAgreement (slots.outside _ _ (Nat.le_refl _) (Nat.le_refl _) written member) count runtime value)
      independent _ (source.inScope pureFrame original rhs present)

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix
