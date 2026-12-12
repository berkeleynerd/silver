module

public import Silver.PredicateBodyAdmission
public import Silver.PredicateBodyFlow
public import Silver.PredicateRawBody
public import Silver.ComposeBooleanDeclarationSource

@[expose] public section

namespace Silver.Predicate.BodyWrappers
open ProcedureCallNative.BodyEquality

/-- An independent typed interpretation of the complete invalid-body model,
including both native discriminants and the preserved scalar values. -/
inductive Ty | number | truth | path | values | flow | scan

@[reducible] def Ty.meaning : Ty → Type
  | .number => Nat | .truth => Bool | .path => PathFacts.Context
  | .values => List Integer.Interval | .flow => ActiveFlow | .scan => BodyScan

structure Calls where
  invalidModel : BodyScan → BodyScan
  invalid : BodyScan → BodyScan

inductive MaskValue | empty | incomingReads | incomingWrites

def MaskValue.render : MaskValue → List String
  | .empty => ["packages", ".", "empty_state_set"]
  | .incomingReads => ["scan", ".", "reads"]
  | .incomingWrites => ["scan", ".", "writes"]

def MaskValue.value (scan : RawBody) : MaskValue → StateCells
  | .empty => emptyCells
  | .incomingReads => scan.reads
  | .incomingWrites => scan.writes

/-- Read_Effect has complete state and routine sets and two independent flags. -/
inductive ReadValue | empty | incoming

def ReadValue.render : ReadValue → List String
  | .empty => ["scalar_expressions", ".", "no_reads"]
  | .incoming => ["scan", ".", "reads"]

def ReadValue.cells (scan : RawBody) : ReadValue → StateCells
  | .empty => emptyCells
  | .incoming => scan.reads

def ReadValue.watched (scan : RawBody) : ReadValue → Bool
  | .empty => false
  | .incoming => scan.watchedObject

def ReadValue.queries (scan : RawBody) : ReadValue → Bool
  | .empty => false
  | .incoming => scan.queriesValidity

def ReadValue.callees (scan : RawBody) : ReadValue → RoutineCells
  | .empty => emptyRoutineCells
  | .incoming => scan.directCallees

inductive Expr : Ty → Type
  | input : Expr .scan
  | count : Expr .scan → Expr .number
  | values : Expr .scan → Expr .values
  | zero : Expr .number
  | falseValue : Expr .truth
  | emptyPath : Expr .path
  | flow : Expr .number → Expr .path → Expr .values → Expr .flow
  | body : Expr .number → Expr .flow → Expr .number → Expr .number → Expr .number →
      Expr .truth → Expr .truth → ReadValue → MaskValue → Expr .scan
  | invalidModel : Expr .scan → Expr .scan

def Expr.eval (calls : Calls) (scan : BodyScan) : Expr ty → ty.meaning
  | .input => scan
  | .count scanExpr => (scanExpr.eval calls scan).count
  | .values scanExpr => (scanExpr.eval calls scan).facts.values
  | .zero => 0 | .falseValue => false | .emptyPath => PathFacts.Context.empty
  | .flow _ pathExpr valuesExpr => ⟨pathExpr.eval calls scan, valuesExpr.eval calls scan⟩
  | .body _ flowExpr positionExpr targetExpr capacityExpr assignedExpr outputExpr _ _ =>
      ⟨positionExpr.eval calls scan, targetExpr.eval calls scan, capacityExpr.eval calls scan,
        flowExpr.eval calls scan, assignedExpr.eval calls scan, outputExpr.eval calls scan, {}, {}, false⟩
  | .invalidModel scanExpr => calls.invalidModel (scanExpr.eval calls scan)

def Expr.render : Expr ty → List String
  | .input => ["scan"]
  | .count scanExpr => scanExpr.render ++ [".", "count"]
  | .values scanExpr => scanExpr.render ++ [".", "facts", ".", "values"]
  | .zero => ["0"] | .falseValue => ["false"] | .emptyPath => ["paths", ".", "empty_context"]
  | .flow countExpr pathExpr valuesExpr =>
      ["(", "count", "=>"] ++ countExpr.render ++ [",", "path", "=>"] ++ pathExpr.render ++
        [",", "values", "=>"] ++ valuesExpr.render ++ [")"]
  | .body countExpr flowExpr positionExpr targetExpr capacityExpr assignedExpr outputExpr reads writes =>
      ["(", "count", "=>"] ++ countExpr.render ++ [",", "facts", "=>"] ++ flowExpr.render ++
        [",", "position", "=>"] ++ positionExpr.render ++ [",", "target", "=>"] ++ targetExpr.render ++
        [",", "capacity", "=>"] ++ capacityExpr.render ++ [",", "assigned", "=>"] ++ assignedExpr.render ++
        [",", "output", "=>"] ++ outputExpr.render ++ [",", "reads", "=>"] ++ reads.render ++
        [",", "writes", "=>"] ++ writes.render ++
        [",", "direct_uses", "=>", "names", ".", "no_operations", ",", "called_uses", "=>", "names", ".", "no_operations",
          ",", "output_on_invalid", "=>", "false", ")"]
  | .invalidModel scanExpr => ["invalid_body_model", "("] ++ scanExpr.render ++ [")"]

def Expr.Sized (calls : Calls) (scan : BodyScan) : Expr ty → Prop
  | .input | .zero | .falseValue | .emptyPath => True
  | .count scanExpr | .values scanExpr | .invalidModel scanExpr => scanExpr.Sized calls scan
  | .flow countExpr pathExpr valuesExpr =>
      countExpr.Sized calls scan ∧ pathExpr.Sized calls scan ∧ valuesExpr.Sized calls scan ∧
        countExpr.eval calls scan ≤ ScalarExpression.maxBindings ∧
        (valuesExpr.eval calls scan).length = countExpr.eval calls scan
  | .body countExpr flowExpr positionExpr targetExpr capacityExpr assignedExpr outputExpr _ _ =>
      countExpr.Sized calls scan ∧ flowExpr.Sized calls scan ∧ positionExpr.Sized calls scan ∧
        targetExpr.Sized calls scan ∧ capacityExpr.Sized calls scan ∧ assignedExpr.Sized calls scan ∧
        outputExpr.Sized calls scan ∧ (flowExpr.eval calls scan).count = countExpr.eval calls scan

def invalidBodyExpr : Expr .scan :=
  .body (.count .input) (.flow (.count .input) .emptyPath (.values .input))
    .zero .zero .zero .falseValue .falseValue .empty .empty

@[reducible] def Ty.storage : Ty → Type
  | .number => Nat | .truth => Bool | .path => PathFacts.Native.Context
  | .values => List Integer.Interval | .flow => RawFlow | .scan => RawBody

/-- Interpret the same record aggregate on all native body fields. Its Count
discriminants are realized by the actual number of stored scalar values. -/
def Expr.raw (invalid : RawBody → RawBody) (scan : RawBody) : Expr ty → ty.storage
  | .input => scan
  | .count scanExpr => (scanExpr.raw invalid scan).count
  | .values scanExpr => (scanExpr.raw invalid scan).facts.values
  | .zero => 0 | .falseValue => false | .emptyPath => PathFacts.Native.empty
  | .flow _ pathExpr valuesExpr => ⟨pathExpr.raw invalid scan, valuesExpr.raw invalid scan⟩
  | .body _ facts position target capacity assigned output reads writes =>
      ⟨position.raw invalid scan, target.raw invalid scan, capacity.raw invalid scan, facts.raw invalid scan,
        assigned.raw invalid scan, output.raw invalid scan, reads.cells scan, writes.value scan,
        reads.watched scan, reads.queries scan, reads.callees scan, {}, {}, false⟩
  | .invalidModel scanExpr => invalid (scanExpr.raw invalid scan)

theorem invalidBody_raw (invalid : RawBody → RawBody) (scan : RawBody) :
    invalidBodyExpr.raw invalid scan = scan.invalid := rfl

inductive Assignment
  | copyFacts
  | path (value : Expr .path)
  | position (value : Expr .number)
  | target (value : Expr .number)
  | capacity (value : Expr .number)
  | assigned (value : Expr .truth)
  | output (value : Expr .truth)
  | reads (value : ReadValue)
  | writes (value : MaskValue)

def Assignment.render (command : Assignment) : List String :=
  let (field, value) := match command with
    | .copyFacts => (["facts"], ["scan", ".", "facts"])
    | .path expr => (["facts", ".", "path"], expr.render)
    | .position expr => (["position"], expr.render)
    | .target expr => (["target"], expr.render)
    | .capacity expr => (["capacity"], expr.render)
    | .assigned expr => (["assigned"], expr.render)
    | .output expr => (["output"], expr.render)
    | .reads expr => (["reads"], expr.render)
    | .writes expr => (["writes"], expr.render)
  ["result", "."] ++ field ++ [":="] ++ value ++ [";"]

def Assignment.run (scan result : RawBody) : Assignment → RawBody
  | .copyFacts => {result with facts := scan.facts}
  | .path value => {result with facts := {result.facts with path := value.raw RawBody.invalid scan}}
  | .position value => {result with position := value.raw RawBody.invalid scan}
  | .target value => {result with target := value.raw RawBody.invalid scan}
  | .capacity value => {result with capacity := value.raw RawBody.invalid scan}
  | .assigned value => {result with assigned := value.raw RawBody.invalid scan}
  | .output value => {result with output := value.raw RawBody.invalid scan}
  | .reads value => {result with
      reads := value.cells scan, watchedObject := value.watched scan, queriesValidity := value.queries scan,
      directCallees := value.callees scan}
  | .writes value => {result with writes := value.value scan}

def invalidAssignments : List Assignment :=
  [.copyFacts, .path .emptyPath, .position .zero, .target .zero, .capacity .zero,
   .assigned .falseValue, .output .falseValue, .reads .empty, .writes .empty]

def implementationTokens : List String :=
  ["begin", "return", "result", ":", "body_scan", "(", "scan", ".", "count", ")", "do"] ++
    invalidAssignments.flatMap Assignment.render ++ ["end", "return", ";", "end", "invalid_body", ";"]

def returnedBody (scan initial : RawBody) : RawBody :=
  invalidAssignments.foldl (Assignment.run scan)
    {initial with directUses := {}, calledUses := {}, outputOnInvalid := false}

/-- The extended return first receives native effect defaults, then the checked
assignments initialize its remaining fields for arbitrary incoming storage. -/
theorem returned_body_model (scan initial : RawBody) (allowProcedureCalls : Bool) :
    returnedBody scan initial = invalidBodyExpr.raw RawBody.invalid scan ∧
    (returnedBody scan initial).count = scan.count ∧
    (returnedBody scan initial).facts.values = scan.facts.values ∧
    (returnedBody scan initial).application allowProcedureCalls =
      ApplicationPackages.invalidApplication (scan.application allowProcedureCalls) :=
  ⟨rfl, rfl, rfl, application_invalid scan allowProcedureCalls⟩

def invalidRhs : Expr .scan := .invalidModel .input

theorem invalidBody_denotation (calls : Calls) (scan : BodyScan) :
    invalidBodyExpr.eval calls scan = invalidBody scan := rfl

theorem invalidBody_sized (calls : Calls) (scan : BodyScan) (capacity : scan.count ≤ ScalarExpression.maxBindings) :
    invalidBodyExpr.Sized calls scan := by
  simpa [invalidBodyExpr, Expr.Sized, Expr.eval, BodyScan.count, ActiveFlow.count] using capacity

structure DefinitionEquations (calls : Calls) : Prop where
  sized : ∀ scan, scan.count ≤ ScalarExpression.maxBindings → invalidBodyExpr.Sized calls scan
  invalidModel : ∀ scan, scan.count ≤ ScalarExpression.maxBindings →
    calls.invalidModel scan = invalidBodyExpr.eval calls scan
  invalid : ∀ scan, scan.count ≤ ScalarExpression.maxBindings → calls.invalid scan = invalidRhs.eval calls scan

theorem invalidModel_meaning {calls} (definitions : DefinitionEquations calls)
    (scan : BodyScan) (capacity : scan.count ≤ ScalarExpression.maxBindings) :
    calls.invalidModel scan = invalidBody scan :=
  (definitions.invalidModel scan capacity).trans (invalidBody_denotation calls scan)

theorem invalid_meaning {calls} (definitions : DefinitionEquations calls)
    (scan : BodyScan) (capacity : scan.count ≤ ScalarExpression.maxBindings) :
    calls.invalid scan = invalidBody scan :=
  (definitions.invalid scan capacity).trans (invalidModel_meaning definitions scan capacity)

def modelCalls : Calls := ⟨invalidBody, invalidBody⟩

theorem model_definitions : DefinitionEquations modelCalls :=
  ⟨invalidBody_sized modelCalls, fun _ _ => rfl, fun _ _ => rfl⟩

def expectedTokens (text : String) : List String := (Source.lexLine text).getD []
def invalidHeader : List String := expectedTokens "(Scan : Body_Scan) return Body_Scan"
def invalidSpec : List String := invalidHeader ++ expectedTokens
  "with Global => null, Post => (Static => Invalid_Body'Result =" ++ invalidRhs.render ++
  ["and", "then", "invalid_body", "'", "result", ".", "count", "=", "scan", ".", "count", "and", "then", "(", "for", "all", "index", "in", "scan", ".", "facts", ".", "values", "'", "range", "=>", "invalid_body", "'", "result", ".", "facts", ".", "values", "(", "index", ")", ".", "lower", "=", "scan", ".", "facts", ".", "values", "(", "index", ")", ".", "lower", "and", "then", "invalid_body", "'", "result", ".", "facts", ".", "values", "(", "index", ")", ".", "upper", "=", "scan", ".", "facts", ".", "values", "(", "index", ")", ".", "upper", ")", ")"]

structure Checked (tokens : List String) : Prop where
  invalidModelHeader : Silver.SourceBridge.functionHeader "invalid_body_model" "is" tokens = some invalidHeader
  invalidModelBody : Silver.SourceBridge.expressionDeclaration "invalid_body_model" tokens =
    some ((invalidBodyExpr.render.drop 1).dropLast, expectedTokens "with Ghost => Static")
  invalidSpec : Silver.SourceBridge.functionHeader "invalid_body" ";" tokens = some invalidSpec
  invalidBody : Silver.SourceBridge.functionHeader "invalid_body" "is" tokens = some invalidHeader
  implementation : Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "invalid_body" tokens = some implementationTokens

end Silver.Predicate.BodyWrappers
