module

public import Silver.ScalarExecutableCalleeBlocks
public import Silver.ScalarInitializerMainExpressionDeclaration
public import Silver.ScalarInitializerMainHeaderSites

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Packages Initializers Ordinary ExpressionFunctions

def ClosedInitializer : (t : Initializers.Target) → t.Operand → Prop
  | .integer .., _ => True
  | .boolean .., term => ClosedCondition term
  | _, _ => False

def ClosedDeclaration (d : Initializers.Declaration) : Prop :=
  ClosedInitializer d.target d.rhs ∧ EntriesAt (WrittenArguments ClosedArgument) d.scope.entries

theorem checkedIntegerRead {file : OriginalFile} {g : Grammar file.prefixBytes IntegerOperand} {caller bodies p flow value}
    (checked : checkInteger g caller bodies p flow = some value) : g.read p = some value.original := by
  obtain ⟨_, read, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, out⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj out
  exact read

/-- Function_Local_At selects only its scalar and Boolean declaration
alternatives. Each concrete initializer keeps its own occurrence table. -/
theorem storedClosed {file arguments ctx scope state before result}
    (source : StoredObjectsAt .closedLocal file arguments ctx scope (storedReaders file ctx scope) state before result)
    (closed : ClosedTextContext (Predicate.contextOf ⟨state, false, false⟩)) (bounded : state.position ≤ file.prefixBytes.length + 1) :
    ∀ d ∈ result.rows, ClosedDeclaration d := by
  induction source with
  | done => simp
  | @step state before selected tail _ _ chosen _ rest ih =>
    have object := selected.property
    have next (d : Initializers.Declaration)
        (head : ClosedDeclaration (selected.val.row file state scope))
        (frame : ClosedTextContext (Predicate.contextOf ⟨selected.val.control file state (scope.caller ctx before), false, false⟩))
        (endAt : (selected.val.control file state (scope.caller ctx before)).position ≤ file.prefixBytes.length + 1)
        (member : d ∈ (tail.withHead (selected.val.row file state scope)).rows) : ClosedDeclaration d :=
      (List.mem_cons.mp member).elim (fun same => same ▸ head) (ih frame endAt d)
    intro d inside
    apply next d _ _ _ inside
    all_goals rcases closedReadKind chosen with ⟨row, eq⟩ | ⟨row, eq⟩ <;> rw [eq] at object ⊢
    · have original := readIntegerDeclaration_iff.mp object
      have bound := original.header ▸ (IntegerHeader.value_extent bounded (original.header ▸ original.visible) (original.header ▸ original.assignment)).2
      have raw := checkedIntegerRead (file := file) original.check
      have site := integerSites .allElements (file := file) bound ((Grammar.recognizes _ bound).mp raw)
      exact site.closed ⟨closed.pure, closed.noArguments, closed.noNames⟩
    · have original := readBooleanDeclaration_iff.mp object
      have bound : (booleanDeclarationParts file.prefixBytes state).valueFirst ≤ file.prefixBytes.length + 1 :=
        fixedAfter_result_bound _ _ ":=" false (by decide)
      obtain ⟨term, input, same⟩ := (Grammar.recognizes _ bound).mp (checkedBooleanRead original.check)
      have site := conditionSites .allElements (file := file) bound input
      have safe := site.closed ⟨closed.pure, closed.noArguments, closed.noNames⟩
      rw [same] at safe
      exact safe
    · exact ⟨closed.pure, closed.noArguments, closed.noNames⟩
    · exact ⟨closed.pure, closed.noArguments, closed.noNames⟩
    · have original := readIntegerDeclaration_iff.mp object
      change row.following ≤ file.prefixBytes.length + 1
      rw [original.semicolon]
      exact fixedAfter_result_bound _ _ ";" false (by decide)
    · have original := readBooleanDeclaration_iff.mp object
      change row.following ≤ file.prefixBytes.length + 1
      rw [original.semicolon]
      exact fixedAfter_result_bound _ _ ";" false (by decide)

private theorem headerClosed {text outer args proc h} (original : ClosedHeaderAt text outer args proc h) :
    ClosedTextContext (Predicate.contextOf ⟨h, false, false⟩) := by
  refine ⟨header_pure original, ?_, original.emptyObjects.2.2.1⟩
  change decide (h.dynamicFirst ≠ 0) = false
  simp [original.emptyObjects.2.2.2]

/-- The closed output prefix reads every output RHS in the pre-output
frame. A skipped input or in-out formal contributes no expression. -/
theorem outputPrefixClosed {file readFrame count catalog static formals state rows final}
    (source : OutputPrefix.SourceAt file readFrame count catalog static
      (initializerLengths file.prefixBytes (procedurePrefixContext readFrame count)) formals state rows final)
    (closed : ClosedTextContext (procedurePrefixContext readFrame count)) :
    ∀ row ∈ rows, ClosedInput row.input.value := by
  induction source with
  | done => simp
  | skip _ _ _ ih => exact ih
  | @output formal rest frame value next rows final _ _ step _ ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · let ctx := procedurePrefixContext readFrame count
      have bounded : OutputPrefix.inputStart file.prefixBytes frame ≤ file.prefixBytes.length + 1 :=
        fixedAfter_result_bound _ _ ":=" false (by decide)
      exact (nativeInputSites (file := file) (ctx := ctx) (catalog := catalog) (policy := NativeInput.ordinary)
        (facts := procedurePrefixFacts readFrame count) (model := ctx.flow) (bodies := static)
        (formal := procedurePrefixFormal formal) (operand := value) bounded step.read).closed closed
    · exact ih row later

/-- Every local block function, including an uncalled one, has closed
initializers, a closed original body and a closed terminal return. -/
theorem localFunctionClosed {d outer arguments prior header lengths after}
    (source : LocalAt d outer arguments prior header lengths after) :
    (∀ row ∈ d.locals.rows, ClosedDeclaration row) ∧ ClosedBlock false d.tail.statements ∧ ClosedInput d.tail.returned.value := by
  have locals := readStoredObjects_source source.declarations
  have names := (congrArg ParserState.names source.parameters.fields).trans
    ((congrArg ParserState.names (source.headerRead.bodyRanges locals).fields).trans source.headerRead.emptyObjects.2.2.1)
  have ctx : ClosedTextContext d.context := ⟨source.contextPure, source.noArguments, names⟩
  exact ⟨storedClosed locals (headerClosed source.headerRead) source.headerValid.1,
    blockClosed source.body.statements (localBlockSites ctx.noArguments source.anchored) ctx,
    returnClosed ctx (source.canonicalLengths ▸ source.body.returned)⟩

/-- Local procedure prefix arguments and ordinary procedure-call inputs may
read named array formals; each Boolean actual is checked in the same closed scope. -/
theorem localProcedureClosed {d outer arguments prior earlier header lengths after}
    (source : ProcedureAt d outer arguments prior earlier header lengths after) :
    (∀ row ∈ d.locals.rows, ClosedDeclaration row) ∧ (∀ row ∈ d.outputs, ClosedInput row.input.value) ∧
      ClosedBlock true d.statements := by
  have locals := readStoredObjects_source source.declarations
  have before := (congrArg ParserState.names source.parameters.fields).trans
    ((congrArg ParserState.names (source.headerRead.bodyRanges locals).fields).trans source.headerRead.emptyObjects.2.2.1)
  have ctx : ClosedTextContext d.context :=
    ⟨source.contextPure, source.noArguments, (congrArg ParserState.names source.outputs.fields).trans before⟩
  have startClosed : ClosedTextContext (procedurePrefixContext d.inputStart d.locals.control.scalarNames.length) := by
    refine ⟨(congrArg ParserState.pure source.outputs.fields).symm.trans ctx.pure, ?_, before⟩
    have same := congrArg ParserState.dynamicFirst source.outputs.fields
    change d.ready.dynamicFirst = d.inputStart.dynamicFirst at same
    change decide (d.inputStart.dynamicFirst ≠ 0) = false
    rw [← same]
    exact ctx.noArguments
  exact ⟨storedClosed locals (headerClosed source.headerRead) source.headerValid.1,
    outputPrefixClosed (source.canonicalLengths ▸ source.outputs) startClosed,
    blockClosed source.body (localBlockSites ctx.noArguments source.anchored) ctx⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
