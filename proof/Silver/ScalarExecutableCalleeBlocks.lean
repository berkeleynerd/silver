module

public import Silver.ScalarExecutableBodySource
public import Silver.ScalarExecutableCalleeOutput
public import Silver.ScalarControlClosedSourceTrace
public import Silver.ScalarCallRoutineReturn

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Initializers Packages ApplicationPackages ControlBlocks

theorem ClosedInput.operandBounds {input} (closed : ClosedInput input) (names store eval state) :
    payloadBounds names store eval state input.term ∧
    ∀ e ∈ input.nested, ∀ arg ∈ e.written, ∀ nested,
      payloadBounds names store nested state arg.2.value :=
  ⟨closed.1.bounds names store eval state, fun e member arg written nested =>
    (closed.2 e member arg written).bounds names store nested state⟩

def ClosedStatement (procedureEffects : Bool) : Statements.Statement → Prop
  | .null => True
  | .assignment _ rhs => ClosedInput rhs.expression
  | .reject => procedureEffects = true
  | .output payload => procedureEffects = true ∧ ClosedOutput payload
  | .textAssignment _ | .arrayAssignment _ => False

def ClosedLoop : Loops.Header → Prop
  | .counted _ low high => ClosedInput (low.original.input ExpressionActual.integer).value ∧
      ClosedInput (high.original.input ExpressionActual.integer).value
  | .range .. | .array .. => True

/-- Both branches and even an unentered loop body retain their source
operands. A procedure's input-output actual names one writable scalar. -/
def ClosedBlock (procedureEffects : Bool) : ControlBlocks.Block → Prop
  | .empty => True
  | .basic stmt rest => ClosedStatement procedureEffects stmt ∧ ClosedBlock procedureEffects rest
  | .procedure call rest =>
      (∀ p v, ProcedureCall.Argument.expression p v ∈ call.payload.inputs → ClosedInput v.value) ∧
        ClosedBlock procedureEffects rest
  | .conditional arm yes no rest => ClosedInput (arm.condition.original.input ExpressionActual.boolean).value ∧
      ClosedBlock procedureEffects yes ∧ ClosedBlock procedureEffects no ∧ ClosedBlock procedureEffects rest
  | .iteration _ _ header body rest => ClosedLoop header ∧ ClosedBlock procedureEffects body ∧ ClosedBlock procedureEffects rest

private theorem statementClosed {file ctx catalog bodies lengths before item after} (closed : ClosedTextContext ctx)
    (source : Statements.StepAt file ctx catalog bodies lengths before item after)
    (sites : StatementSites file ctx item) : ClosedStatement ctx.procedureEffects item := by
  cases source with
  | null => trivial
  | reject h =>
    change ctx.procedureEffects = true
    simpa only [ParseContext.argumentEffectsAllowed, closed.noArguments, Bool.false_or] using h.argumentEffectsAllowed
  | assignment => exact sites.closed closed
  | output h _ _ _ =>
    exact ⟨by simpa only [ParseContext.outputAllowed, closed.pure, Bool.not_true, Bool.false_or] using h.outputAllowed,
      closedOutput closed h sites⟩
  | textAssignment h _ =>
    obtain ⟨_, checked, _⟩ := h.checked
    obtain ⟨_, _, _, _, impure, _⟩ := TextAssignment.Payload.checked checked
    exact Bool.noConfusion (closed.pure.symm.trans impure)
  | arrayAssignment _ selected _ _ _ _ =>
    have denied : Basic.Guard.array.eval file.prefixBytes ctx before.scan = false := by
      simp only [Basic.Guard.array, Basic.Guard.eval, closed.pure, Bool.not_true, Bool.false_and]
    simp only [Basic.kind, denied, Bool.false_eq_true, ite_false, ArrayWrite.Reading.kind] at selected
    repeat' split at selected
    all_goals contradiction

theorem blockClosed {file ctx catalog bodies layout lengths before code after}
    (source : Composition file ctx catalog bodies layout lengths before code after)
    (sites : BlockSites file ctx code) (closed : ClosedTextContext ctx) : ClosedBlock ctx.procedureEffects code := by
  induction source with
  | empty => trivial
  | basic head _ tail => exact ⟨statementClosed closed head sites.1, tail sites.2 closed⟩
  | procedure head _ tail =>
    exact ⟨fun p v member => (sites.1 _ member (argumentBounded head member)).closed closed, tail sites.2 closed⟩
  | conditional _ _ _ _ _ _ _ _ yes no tail =>
    exact ⟨sites.1.closed closed, yes sites.2.1 closed, no sites.2.2.1 closed, tail sites.2.2.2 closed⟩
  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands checked analysis names readers enters _ exits _ _ inside tail =>
    refine ⟨?_, sites.1.2.2 ▸ inside sites.2.2.1 (sites.1.2.1 closed), tail sites.2.2.2 closed⟩
    cases header with
    | counted => exact ⟨sites.2.1.1.closed closed, sites.2.1.2.closed closed⟩
    | range | array => trivial

/-- Both ordinary function returns and their package counterparts call
Function_Result_At at the cursor after the original return keyword. -/
theorem returnClosed {file ctx catalog scan static mark input} (closed : ClosedTextContext ctx)
    (read : RoutineReturn.read file ctx catalog scan static (initializerLengths file.prefixBytes ctx) mark = some input) :
    ClosedInput input.value := by
  dsimp only [RoutineReturn.read] at read
  split at read
  · contradiction
  · exact (nativeInputSites (fixedAfter_result_bound _ _ "return" true (by decide)) read).closed closed

/-- The ordinary local routine reader uses zero dynamic source offsets.
Its anchored trace recovers the exact grammar at every nested loop scope. -/
theorem localBlockSites {file ctx cat procedures static before stop required code}
    (closed : ctx.hasArguments = false)
    (trace : ClosedPhysical.SourceTrace file ctx cat procedures static before stop required code) : BlockSites file ctx code := by
  let tables := ControlNative.Ordinary.atCatalog (fun c => CatalogDeclarations.lookup c ctx.arrayTypes) cat static
  let p := ClosedPhysical.machine file ctx tables
  let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, ctx, cat, procedures⟩
  have model : (p.native scope).model = ctx :=
    congrArg (fun c : ParseContext => {c with scalarNames := ctx.scalarNames}) (ClosedPhysical.nativeContext_model ctx closed)
  exact ordinaryBodySites (p := p) (scope := scope) (fun _ => rfl) model trace

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
