module

public import Silver.ScalarExecutableControlSites
public import Silver.ScalarExecutableTextAssignments

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Packages Initializers ApplicationPackages Statements

def StatementSites (file : OriginalFile) (ctx : ParseContext) : Statements.Statement → Prop
  | .null | .reject => True
  | .assignment _ rhs => ExpressionSites file ctx rhs.expression
  | .arrayAssignment p => ExpressionSites file ctx p.subscript.value ∧ ExpressionSites file ctx p.value.value
  | .textAssignment p => EntriesAt (HeaderEntry file.prefixBytes ctx.names) p.value.value.entries ∧ AddressSites file ctx p.form
  | .output p => EntriesAt (WrittenArguments (SourceArgument file.prefixBytes ctx)) p.operand.value.entries

def StatementBounds (ctx : ParseContext) (static reached : Bodies) (store : TextStore) (state : State) : Statements.Statement → Prop
  | .null | .reject => True
  | .assignment _ rhs => ExpressionBounds ctx static reached store state rhs.expression
  | .arrayAssignment p => ExpressionBounds ctx static reached store state p.subscript.value ∧
      ExpressionBounds ctx static reached store state p.value.value
  | .textAssignment p => ∃ rhs written, OperandBounds ctx static reached store state p.value rhs ∧
      AddressBounds ctx static reached store state p.target p.form ∧ p.evaluate ctx reached state = some written ∧
      HeaderTextFrame ctx.names (store.withValues (Bindings.put state.values p.target written))
        {state with values := Bindings.put state.values p.target written}
  | .output p => ∃ bytes, OperandBounds ctx static reached store state p.operand bytes ∧ p.emit ctx reached state = some (p.op.effect bytes)

private theorem readInteger {g : Grammar text IntegerOperand} {caller bodies p flow value}
    (checked : checkInteger g caller bodies p flow = some value) : g.read p = some value.original := by
  obtain ⟨_, read, next⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, done⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj done
  exact read

theorem statementSites {file : OriginalFile} {ctx catalog static before item after}
    (source : StepAt file ctx catalog static (initializerLengths file.prefixBytes ctx) before item after) :
    StatementSites file ctx item := by
  cases source with
  | null | reject => trivial
  | assignment _ _ original _ bound _ _ _ _ =>
    cases original with
    | integer _ checked _ => exact integerSites .allElements bound checked
    | boolean _ _ _ checked => exact conditionSites .allElements bound checked
  | arrayAssignment _ _ original _ _ _ =>
    have read := readInteger original.index
    exact ⟨integerSites .noElements original.bounded ((Grammar.recognizes _ original.bounded).mp read),
      nativeInputSites original.valueBounded original.value⟩
  | textAssignment original ready => exact assignmentSites original ready rfl
  | output original _ _ _ => exact textEntries original.operand.2.2 original.operand.2.1 (sourceArguments.1 .allElements _)

/-- The original statement check uses the reached flow and runtime. Its
source-derived sites identify each String and nested Boolean operand even when
the control proof has abstracted the length reader of a nested loop. -/
theorem statementBounds {file : OriginalFile} {ctx : ParseContext} {catalog static reached store state lengths} {before : ApplicationScan} {item after}
    (sites : StatementSites file ctx item) (source : StepAt file ctx catalog static lengths before item after)
    (readers : ReaderFacts file ctx catalog static lengths) (runtime : TextRuntime ctx static reached store state)
    (allowed : (callerAt ctx).Allows (ctx.flow before.scan.facts) state) :
    StatementBounds ctx static reached store state item := by
  cases source with
  | null | reject => trivial
  | assignment _ _ original start bound compatible within _ _ =>
    cases original with
    | integer _ chosen _ =>
      have parsed := readers.readers.integer .allElements _ compatible within start bound chosen
      exact ⟨trivial, runtime.table (file := file) parsed.readable sites.headers⟩
    | boolean _ _ _ chosen =>
      have parsed := readers.readers.condition .allElements start bound compatible within chosen
      exact runtime.booleanBounds sites parsed.source parsed.branches.checked allowed
  | arrayAssignment _ _ original arrays _ _ =>
    obtain ⟨idx, rhs, _, accepted, _⟩ := original.checked readers.readers arrays readers.body
    have checks := ArrayWrite.Payload.checked accepted
    exact ⟨runtime.input sites.1 idx checks.2.1 allowed, runtime.input sites.2 rhs checks.2.2.2.1 allowed⟩
  | textAssignment original ready => exact assignmentBoundsAt original ready sites.1 sites.2 runtime allowed
  | output original _ compatible within =>
    exact outputBoundsAt original (fun e found arg written => (sites e found arg written).header)
      runtime (readers.readers.integer .allElements _ compatible within) within allowed

open ControlBlocks in
def BlockSites (file : OriginalFile) (ctx : ParseContext) : ControlBlocks.Block → Prop
  | .empty => True
  | .basic head rest => StatementSites file ctx head ∧ BlockSites file ctx rest
  | .procedure call rest => ProcedureSites file ctx call ∧ BlockSites file ctx rest
  | .conditional arm yes no rest => ExpressionSites file ctx (arm.condition.original.input ExpressionActual.boolean).value ∧
      BlockSites file ctx yes ∧ BlockSites file ctx no ∧ BlockSites file ctx rest
  | .iteration inner _ header body rest => (inner.names = ctx.names ∧ (ClosedTextContext ctx → ClosedTextContext inner) ∧
      inner.procedureEffects = ctx.procedureEffects) ∧ LoopSites file ctx header ∧
      BlockSites file inner body ∧ BlockSites file ctx rest

theorem BlockSites.append {file ctx a b} (one : BlockSites file ctx a) (two : BlockSites file ctx b) :
    BlockSites file ctx (a.append b) := by
  induction a with
  | empty => exact two
  | basic _ _ ih | procedure _ _ ih => exact ⟨one.1, ih one.2⟩
  | conditional _ _ _ _ _ _ ih | iteration _ _ _ _ _ _ ih => exact ⟨one.1, one.2.1, one.2.2.1, ih one.2.2.2⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
