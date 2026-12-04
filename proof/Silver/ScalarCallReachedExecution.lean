module

public import Silver.ScalarCallSourceTable
public import Silver.ScalarCallBodyDeclarations
public import Silver.ApplicationAtomSafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Packages PackageBindings

def callerAt (ctx : Predicate.ParseContext) : Caller :=
  ⟨ctx.hasArguments, ctx.names.shape, ctx.analysis, ArrayBindings.booleanAnalysis ctx.arrayNames
    (BooleanBindings.analysis ctx.booleanNames), fun _ => True, ctx.argumentEffectsAllowed⟩

/-- The inherited condition reader requires a dynamic argument for a validity
test. The mixed call site also permits that test inside a procedure body. -/
theorem inherited_condition_readable (ctx : Predicate.ParseContext) (term : Predicate.Condition)
    (readable : term.Readable ctx.hasArguments (callerAt ctx).shape (callerAt ctx).booleans) :
    term.Readable (callerAt ctx).validityAllowed (callerAt ctx).shape (callerAt ctx).booleans := by
  induction term with
  | inputValid => exact Bool.or_eq_true_iff.mpr (Or.inl readable)
  | booleanLiteral | booleanName | booleanArrayRead | stringCompare | lengthCompare | scalarCompare | characterCompare =>
    exact readable
  | parenthesized _ ih | negated _ ih => exact ih readable
  | andThen _ _ left right | orElse _ _ left right | eager _ _ _ left right | booleanCompare _ _ _ left right =>
    exact ⟨left readable.1, right readable.2⟩

structure CheckedReading where
  original : WrittenCall ReadExpression
  domain : ScalarType

def checkWrittenWith (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (read : FunctionBindings.Formal → Nat → Option (ParsedInput ReadExpression))
    (bodies : Bodies) (p : Nat) (kind : FunctionBindings.ScalarKind) (flow : Predicate.Flow) : Option CheckedReading := do
  let original ← readWrittenCall file.text ctx catalog mask read p kind
  let entry := original.entry file p kind ReadExpression.term
  let domain ← checkAt (expressionActualOps (callerAt ctx)) (original.materialize file p kind).nested bodies flow entry.key
  some ⟨original, domain⟩

def CheckedReading.evaluateWith (checked : CheckedReading) (file : OriginalFile) (ctx : Predicate.ParseContext)
    (bodies : Bodies) (p : Nat) (kind : FunctionBindings.ScalarKind) (state : State) : Option Value :=
  let key := (checked.original.entry file p kind ReadExpression.term).key
  evaluateAt (expressionActualOps (callerAt ctx)) (checked.original.materialize file p kind).nested
    bodies state key

/-- The checker uses source-selected definitions and their signatures. The
choice of private frame for this static check is immaterial by
`checkAt_declarations`. -/
def checkWrittenCall (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (read : FunctionBindings.Formal → Nat → Option (ParsedInput ReadExpression))
    (defs : List Definition) (routines : List PhasedRoutineEntry) (schema : StateSchema)
    (p : Nat) (kind : FunctionBindings.ScalarKind) (flow : Predicate.Flow) : Option CheckedReading :=
  checkWrittenWith file ctx catalog mask read (programBodies defs routines (initialState schema)) p kind flow

def CheckedReading.evaluate (checked : CheckedReading) (file : OriginalFile) (ctx : Predicate.ParseContext)
    (defs : List Definition) (routines : List PhasedRoutineEntry) (p : Nat) (kind : FunctionBindings.ScalarKind)
    (privateFrame : Frame) (state : State) : Option Value :=
  checked.evaluateWith file ctx (programBodies defs routines privateFrame) p kind state

theorem checked_with_bodies {file : OriginalFile} {ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {static reached : Bodies} {p kind flow checked} (started : file.first ≤ p)
    (bounded : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (operands : ∀ formal start value, p < start → start ≤ file.prefixBytes.length + 1 →
      g.At formal start value → PayloadFacts file (callerAt ctx) start value)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ incoming, body.Sound ((callerAt ctx).Allows incoming))
    (accepted : checkWrittenWith file ctx catalog mask g.read static p kind flow = some checked)
    (state : State) (allowed : (callerAt ctx).Allows flow state) :
    WrittenCallAt file.text ctx catalog mask g p kind checked.original ∧
      ∃ value, checked.evaluateWith file ctx reached p kind state = some value ∧ checked.domain.Contains value := by
  obtain ⟨original, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨domain, admitted, finished⟩ := Option.bind_eq_some_iff.mp rest
  cases finished
  have written := (readWrittenCall_iff bounded).mp parsed
  have table := written.materialize_in_unit started bounded valid operands
  have agrees := checked_execution (expressionActualOps_sound (callerAt ctx)) table.readable safe
  let entries := (original.materialize file p kind).nested
  let root := (original.entry file p kind ReadExpression.term).key
  change checkAt (expressionActualOps (callerAt ctx)) entries static flow root = some domain at admitted
  rw [checkAt_declarations _ _ same] at admitted
  exact ⟨written, agrees flow root domain admitted state allowed⟩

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
  exact checked_with_bodies started bounded fileValid (fun f start value _ _ => operands f start value)
    (programBodies_declarations defs routines (initialState schema) privateFrame)
    (program_bodies_sound (callerAt ctx) (fun _ => privateFrame) localChecked valid forms packages (fun _ _ => privateFits))
    accepted state allowed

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
