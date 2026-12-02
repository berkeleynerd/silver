module

public import Silver.ScalarExecutableTextOperands
public import Silver.ScalarCallMixedStatements

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Initializers Packages ApplicationPackages

/-- The original operand and each nested actual in its occurrence table. -/
def ExpressionSites (file : OriginalFile) (ctx : ParseContext) (value : ReadExpression) : Prop :=
  HeaderArgument file.prefixBytes ctx.names value.term ∧ EntriesAt (HeaderEntry file.prefixBytes ctx.names) value.nested

def ExpressionBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State)
    (value : ReadExpression) : Prop :=
  payloadBounds ctx.names store (evaluateAt (expressionActualOps (callerAt ctx)) value.nested reached) state value.term ∧
    TableBounds ctx static reached store state value.nested

theorem conditionSites {file : OriginalFile} {ctx catalog mask model bodies facts p r} (mode)
    (bounded : p ≤ file.prefixBytes.length + 1)
    (read : ((reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)).condition mode).At facts p r) :
    ExpressionSites file ctx (r.original.input ExpressionActual.boolean).value :=
  ⟨⟨ctx, rfl, reachedHeaderSites mode read⟩, reachedConditionEntries mode bounded read⟩

theorem integerSites {file : OriginalFile} {ctx catalog mask model bodies facts p r} (mode)
    (bounded : p ≤ file.prefixBytes.length + 1)
    (read : ((reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)).integer mode facts).At p r) :
    ExpressionSites file ctx (r.input ExpressionActual.integer).value :=
  ⟨trivial, reachedIntegerEntries mode facts bounded read⟩

/-- Both scalar formals and nominal array formals come from the original input
reader. Each Boolean formal retains its reached short-circuit structure. -/
theorem nativeInputSites {file : OriginalFile} {ctx catalog policy facts model bodies formal p operand}
    (bounded : p ≤ file.prefixBytes.length + 1)
    (read : NativeInput.readAt file ctx catalog policy facts model bodies (initializerLengths file.prefixBytes ctx) formal p = some operand) :
    ExpressionSites file ctx operand.value := by
  have observed := (readReachedInput_iff bounded).mp read
  clear read
  cases observed with
  | array => exact ⟨trivial, fun _ missing => by cases missing⟩
  | integer _ _ _ chosen _ _ _ => exact integerSites policy.mode bounded chosen
  | boolean _ _ _ chosen => exact conditionSites policy.mode bounded chosen

theorem TextRuntime.booleanBounds {file : OriginalFile} {ctx static reached store state}
    (runtime : TextRuntime ctx static reached store state) {value : Parsed BooleanOperand} {flow branches p}
    (sites : ExpressionSites file ctx (value.input ExpressionActual.boolean).value)
    (original : Facts file (callerAt ctx) ExpressionActual.boolean p value)
    (checked : value.value.term.analyze (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) value.value.entries static) flow = some branches)
    (allowed : (callerAt ctx).Allows flow state) : ExpressionBounds ctx static reached store state (value.input ExpressionActual.boolean).value := by
  obtain ⟨parse, names, chosen⟩ := sites.1
  rw [checkAt_declarations _ _ runtime.declarations] at checked
  have calls := checked_execution (expressionActualOps_sound _) original.readable runtime.callees
  exact ⟨names ▸ value.value.term.headerBounds (names.symm ▸ runtime.frame) calls allowed runtime.printable runtime.capacity
    chosen original.term checked, runtime.table (file := file) original.readable sites.2⟩

theorem TextRuntime.input {file : OriginalFile} {ctx static reached store state} (runtime : TextRuntime ctx static reached store state)
    {p : Nat} {value : ParsedInput ReadExpression} {flow domain}
    (sites : ExpressionSites file ctx value.value) (original : PayloadFacts file (callerAt ctx) p value)
    (checked : value.value.term.check (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) value.value.nested static) flow domain = true)
    (allowed : (callerAt ctx).Allows flow state) : ExpressionBounds ctx static reached store state value.value := by
  have table := runtime.table (file := file) original.readable sites.2
  refine ⟨?_, table⟩
  have readable := original.term
  have written := sites.1
  cases term : value.value.term with
  | integer | array => trivial
  | boolean b =>
    rw [term] at written checked readable
    obtain ⟨parse, names, chosen⟩ := written
    cases domain with
    | integer | array => contradiction
    | boolean =>
      obtain ⟨_, analyzed⟩ := Option.isSome_iff_exists.mp checked
      rw [checkAt_declarations _ _ runtime.declarations] at analyzed
      exact names ▸ b.headerBounds (names.symm ▸ runtime.frame)
        (checked_execution (expressionActualOps_sound _) original.readable runtime.callees) allowed runtime.printable runtime.capacity
        chosen readable analyzed

/-- A scalar assignment's Boolean expression, scalar call results and nested
actuals all use the incoming runtime state of the original statement. -/
theorem scalarAssignmentBounds {file : OriginalFile} {ctx catalog static reached store state scan rhs}
    (source : Assignments.At file ctx (reachedSource file ctx catalog ⟨0, 0⟩ ctx.flow static (initializerLengths file.prefixBytes ctx))
      ctx.flow static scan rhs)
    (readers : Statements.ReaderFacts file ctx catalog static (initializerLengths file.prefixBytes ctx))
    (start : file.first ≤ scalarAssignmentStart file.prefixBytes scan) (bounded : scalarAssignmentStart file.prefixBytes scan ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount scan.facts) (within : scan.facts.path.Bounded)
    (runtime : TextRuntime ctx static reached store state) (allowed : (callerAt ctx).Allows (ctx.flow scan.facts) state) :
    ExpressionBounds ctx static reached store state rhs.expression := by
  cases source with
  | integer _ chosen _ =>
    have original := readers.readers.integer .allElements scan.facts compatible within start bounded chosen
    exact ⟨trivial, runtime.table (file := file) original.readable (reachedIntegerEntries .allElements _ bounded chosen)⟩
  | boolean _ _ _ chosen =>
    have original := readers.readers.condition .allElements start bounded compatible within chosen
    exact runtime.booleanBounds (conditionSites .allElements bounded chosen) original.source original.branches.checked allowed

private theorem integerRead {g : Grammar text IntegerOperand} {caller bodies p flow value}
    (checked : checkInteger g caller bodies p flow = some value) : g.read p = some value.original := by
  obtain ⟨parsed, read, next⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj done
  exact read

/-- An array write checks the subscript and the replacement in the same
pre-write store, including String comparisons in either occurrence table. -/
theorem arrayAssignmentBounds {file : OriginalFile} {ctx catalog static reached store state scan value}
    (source : ArrayWrite.At file ctx catalog static (initializerLengths file.prefixBytes ctx) scan value)
    (readers : Statements.ReaderFacts file ctx catalog static (initializerLengths file.prefixBytes ctx))
    (arrays : ctx.ArraysReady file.prefixBytes)
    (runtime : TextRuntime ctx static reached store state) (allowed : (callerAt ctx).Allows (ctx.flow scan.facts) state) :
    ExpressionBounds ctx static reached store state value.payload.subscript.value ∧
      ExpressionBounds ctx static reached store state value.payload.value.value := by
  obtain ⟨idx, rhs, _, accepted, _⟩ := source.checked readers.readers arrays readers.body
  have checks := ArrayWrite.Payload.checked accepted
  have index := integerRead source.index
  have sites := integerSites .noElements source.bounded ((Grammar.recognizes _ source.bounded).mp index)
  exact ⟨runtime.input sites idx checks.2.1 allowed, runtime.input (nativeInputSites source.valueBounded source.value) rhs checks.2.2.2.1 allowed⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
