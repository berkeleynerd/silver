module

public import Silver.ScalarCallSourceTable
public import Silver.ScalarCallBodyDeclarations
public import Silver.ApplicationAtomSafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Packages PackageBindings

def callerAt (ctx : Predicate.ParseContext) : Caller :=
  ⟨ctx.hasArguments, ctx.names.shape, ctx.analysis, ArrayBindings.booleanAnalysis ctx.arrayNames
    (BooleanBindings.analysis ctx.booleanNames), fun _ => True⟩

structure CheckedReading where
  original : WrittenCall ReadExpression
  domain : ScalarType

/-- The checker uses source-selected definitions and their signatures. The
choice of private frame for this static check is immaterial by
`checkAt_declarations`. -/
def checkWrittenCall (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (read : FunctionBindings.Formal → Nat → Option (ParsedInput ReadExpression))
    (defs : List Definition) (routines : List PhasedRoutineEntry) (schema : StateSchema)
    (p : Nat) (kind : FunctionBindings.ScalarKind) (flow : Predicate.Flow) : Option CheckedReading := do
  let original ← readWrittenCall file.text ctx catalog mask read p kind
  let entry := original.entry file p kind ReadExpression.term
  let domain ← checkAt (expressionActualOps (callerAt ctx)) (original.materialize file p kind).nested
    (programBodies defs routines (initialState schema)) flow entry.key
  some ⟨original, domain⟩

def CheckedReading.evaluate (checked : CheckedReading) (file : OriginalFile) (ctx : Predicate.ParseContext)
    (defs : List Definition) (routines : List PhasedRoutineEntry) (p : Nat) (kind : FunctionBindings.ScalarKind)
    (privateFrame : Frame) (state : State) : Option Value :=
  let key := (checked.original.entry file p kind ReadExpression.term).key
  evaluateAt (expressionActualOps (callerAt ctx)) (checked.original.materialize file p kind).nested
    (programBodies defs routines privateFrame) state key

private theorem checked_with_frame {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {defs routines schema library p kind flow checked} (started : file.first ≤ p)
    (bounded : p ≤ file.prefixBytes.length + 1) (fileValid : file.Valid)
    (operands : ∀ formal start value, g.At formal start value → PayloadFacts file (callerAt ctx) start value)
    (localChecked : DefinitionsChecked [] defs) (valid : schema.Valid)
    (forms : ∀ entry ∈ routines, entry.Form schema) (packages : checkPhasedLibrary schema routines = some library)
    (accepted : checkWrittenCall file ctx catalog mask g.read defs routines schema p kind flow = some checked)
    (privateFrame : Frame) (privateFits : schema.Fits privateFrame)
    (state : State) (allowed : (callerAt ctx).Allows flow state) :
    WrittenCallAt file.text ctx catalog mask g p kind checked.original ∧
      ∃ value, checked.evaluate file ctx defs routines p kind privateFrame state = some value ∧ checked.domain.Contains value := by
  obtain ⟨original, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨domain, admitted, finished⟩ := Option.bind_eq_some_iff.mp rest
  cases finished
  have written := (readWrittenCall_iff bounded).mp parsed
  have table := written.materialize started bounded fileValid operands
  have agrees := checked_expression_actuals (callerAt ctx) (fun _ => privateFrame) localChecked valid forms packages
    (fun _ _ => privateFits) table.readable
  let entries := (original.materialize file p kind).nested
  let root := (original.entry file p kind ReadExpression.term).key
  change checkAt (expressionActualOps (callerAt ctx)) entries (programBodies defs routines (initialState schema)) flow root = some domain at admitted
  rw [checkAt_declarations _ _ (programBodies_declarations defs routines (initialState schema) privateFrame)] at admitted
  exact ⟨written, agrees flow root domain admitted state allowed⟩

def mainState (reached : Applications.Execution) (input : Source) (valid : Bool) : State :=
  ⟨reached.values, input, valid, reached.integers, reached.booleans⟩

/-- The private state belongs to the same reached execution as Main's
expression stores. Each following call obtains its own reached execution
after any intervening procedure writes. -/
theorem checked_after_main {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {defs routines schema library p kind flow checked} {reached : Applications.Execution}
    {input validInput rejected ordinary}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (fileValid : file.Valid)
    (operands : ∀ formal start value, g.At formal start value → PayloadFacts file (callerAt ctx) start value)
    (localChecked : DefinitionsChecked [] defs) (valid : schema.Valid)
    (forms : ∀ entry ∈ routines, entry.Form schema) (packages : checkPhasedLibrary schema routines = some library)
    (accepted : checkWrittenCall file ctx catalog mask g.read defs routines schema p kind flow = some checked)
    (execution : Applications.ExecutionSound schema ctx.names.shape ctx.analysis flow input validInput rejected reached ordinary) :
    WrittenCallAt file.text ctx catalog mask g p kind checked.original ∧
      ∃ value, checked.evaluate file ctx defs routines p kind reached.globals (mainState reached input validInput) = some value ∧
        checked.domain.Contains value :=
  checked_with_frame started bounded fileValid operands localChecked valid forms packages accepted reached.globals
    execution.globals _ ⟨trivial, execution.state, _, execution.next, execution.scalars⟩

theorem checked_initial_main {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {defs routines schema library p kind flow checked} {state : State} {rejected}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (fileValid : file.Valid)
    (operands : ∀ formal start value, g.At formal start value → PayloadFacts file (callerAt ctx) start value)
    (localChecked : DefinitionsChecked [] defs) (valid : schema.Valid)
    (forms : ∀ entry ∈ routines, entry.Form schema) (packages : checkPhasedLibrary schema routines = some library)
    (accepted : checkWrittenCall file ctx catalog mask g.read defs routines schema p kind flow = some checked)
    (bindings : Bindings.Fits ctx.names.shape state.input state.values)
    (incoming : flow.Allows state.inputValid state.input.length rejected state.integers) :
    WrittenCallAt file.text ctx catalog mask g p kind checked.original ∧
      ∃ value, checked.evaluate file ctx defs routines p kind (initialState schema) state = some value ∧ checked.domain.Contains value :=
  checked_with_frame started bounded fileValid operands localChecked valid forms packages accepted (initialState schema)
    (initialState_fits valid) _ ⟨trivial, bindings, _, incoming⟩

theorem checked_after_package {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {defs routines schema library p kind flow checked} {reached before : SharedState} {layout : FrameLayout} {ordinary}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (fileValid : file.Valid)
    (operands : ∀ formal start value, g.At formal start value → PayloadFacts file (callerAt ctx) start value)
    (localChecked : DefinitionsChecked [] defs) (valid : schema.Valid)
    (forms : ∀ entry ∈ routines, entry.Form schema) (packages : checkPhasedLibrary schema routines = some library)
    (accepted : checkWrittenCall file ctx catalog mask g.read defs routines schema p kind flow = some checked)
    (closed : ctx.names.shape = Bindings.emptyShape)
    (execution : SharedStepSound schema layout ctx.analysis flow before reached ordinary) :
    WrittenCallAt file.text ctx catalog mask g p kind checked.original ∧
      ∃ value, checked.evaluate file ctx defs routines p kind reached.globals (scalarState (reached.view layout)) = some value ∧
        checked.domain.Contains value := by
  apply checked_with_frame started bounded fileValid operands localChecked valid forms packages accepted _ execution.globals
  refine ⟨trivial, ?_, false, execution.allowed⟩
  change Bindings.Fits ctx.names.shape [] Bindings.emptyValues
  rw [closed]
  exact Bindings.empty_fits []

end Silver.ScalarFunctions.Occurrence
