module

public import Silver.NamesExpressions
public import Silver.SourceDeclarations
public import Silver.NamesSpecCertificate

@[expose] public section

namespace Silver.Names.OperationSetSource
open Silver.SourceBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

inductive Variable | firstArg | secondArg | uses

def Variable.name : Variable → String
  | .firstArg => "left" | .secondArg => "right" | .uses => "uses"

structure Inputs where
  left : OperationSet := {}
  right : OperationSet := {}
  uses : OperationSet := {}
  queried : Bool := false

def Inputs.read (input : Inputs) : Variable → OperationSet
  | .firstArg => input.left | .secondArg => input.right | .uses => input.uses

inductive Bit
  | queried
  | member (array : Variable) (operation : Operation)

def Bit.eval (input : Inputs) : Bit → Bool
  | .queried => input.queried
  | .member array op => (input.read array).get op

def Bit.render : Bit → List String
  | .queried => ["queried"]
  | .member array op => [array.name, "(", Native.operationName op, ")"]

/-- Each Boolean expression has two atomic operands, retaining Ada's source
parentheses on array indexing. Array disjunction has its pointwise meaning. -/
inductive Expr : Type → Type
  | union (left right : Variable) : Expr OperationSet
  | either (left right : Bit) : Expr Bool
  | update (array : Variable) (op : Operation) (left right : Bit) : Expr OperationSet

def Expr.eval (input : Inputs) : Expr α → α
  | .union lhs rhs => OperationSet.ofFunction fun op => (input.read lhs).get op || (input.read rhs).get op
  | .either left right => left.eval input || right.eval input
  | .update array op left right => (input.read array).set op (left.eval input || right.eval input)

def Expr.render : Expr α → List String
  | .union lhs rhs =>
      ["for", "op", "in", "operation_kind", "=>", lhs.name, "(", "op", ")", "or", rhs.name, "(", "op", ")"]
  | .either left right => left.render ++ ["or"] ++ right.render
  | .update array op left right =>
      [array.name, "with", "delta", Native.operationName op, "=>"] ++ left.render ++ ["or"] ++ right.render

def unionBody : Expr OperationSet := .union .firstArg .secondArg
def queryBody : Expr OperationSet := .update .uses .validity (.member .uses .validity) .queried
def outputBody : Expr Bool := .either (.member .uses .output) (.member .uses .partialOutput)
def argumentsBody : Expr Bool := .either (.member .uses .validity) (.member .uses .reject)

def unionContract := expectedTokens
  "with Global => null, Post => (Static => (for all Op in Operation_Kind => Union'Result (Op) = (Left (Op) or Right (Op))))"

def queryContract := expectedTokens
  "with Global => null, Post => (Static => (for all Op in Operation_Kind => With_Validity_Query'Result (Op) = (Uses (Op) or (Op = Validity_Call and Queried))))"

def Checked : Prop :=
  typeDeclaration "operation_set" Source.namesSpecTokens = some (expectedTokens "array (Operation_Kind) of Boolean with Pack") ∧
  Source.declaration "no_operations" Source.namesSpecTokens = some (expectedTokens "constant Operation_Set := (others => False)") ∧
  expressionDeclaration "union" Source.namesSpecTokens = some (unionBody.render, unionContract) ∧
  expressionDeclaration "with_validity_query" Source.namesSpecTokens = some (queryBody.render, queryContract) ∧
  expressionDeclaration "may_output" Source.namesSpecTokens = some (outputBody.render, expectedTokens "with Global => null") ∧
  expressionDeclaration "requires_arguments" Source.namesSpecTokens = some (argumentsBody.render, expectedTokens "with Global => null")

theorem checked : Checked := by
  unfold Checked
  repeat' apply And.intro
  all_goals decide +kernel

theorem meanings (left right uses : OperationSet) (queried : Bool) :
    unionBody.eval {left, right} = left.union right ∧
    queryBody.eval {uses, queried} = uses.withValidityQuery queried ∧
    outputBody.eval {uses} = uses.mayOutput ∧ argumentsBody.eval {uses} = uses.requiresArguments :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The quantified native postconditions cover every index of the packed set. -/
theorem pointwise (left right uses : OperationSet) (queried : Bool) (op : Operation) :
    (unionBody.eval {left, right}).get op = (left.get op || right.get op) ∧
      (queryBody.eval {uses, queried}).get op = (uses.get op || (decide (op = .validity) && queried)) := by
  refine ⟨OperationSet.get_union .., ?_⟩
  change (uses.withValidityQuery queried).get op = _
  rw [OperationSet.withValidityQuery, OperationSet.get_set]
  by_cases same : op = .validity
  · subst op
    simp [OperationSet.get]
  · simp [same]

end Silver.Names.OperationSetSource
