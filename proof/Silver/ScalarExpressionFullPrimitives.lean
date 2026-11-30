module

public import Silver.ScalarExpressionNativeExpressions

@[expose] public section

namespace Silver.ScalarExpression.Native
open ScalarReadEffects

set_option backward.dsimp.instances true
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The scalar parameters share the retained native context. Full values bind
all five native fields, including arbitrary read masks. -/
structure FullContext where
  base : Context := {}
  operand : FullResult := fullInvalid
  left : FullResult := fullInvalid
  right : FullResult := fullInvalid
  value : FullResult := fullInvalid

def FullContext.locals (ctx : FullContext) : Locals
  | .fullResult, "operand" => ctx.operand
  | .fullResult, "left" => ctx.left
  | .fullResult, "right" => ctx.right
  | .fullResult, "value" => ctx.value
  | ty, name => ctx.base.locals ty name

def fullLiteralBody : Expr .fullResult :=
  let number : Expr .literal := .variable "number"
  let value := Expr.field .literalValue number
  let signed := Expr.group (.ite (.variable "negative") (.neg value) value)
  let checked : Expr .check := .variable "checked"
  .locals <| .local "checked" ["scalars", ".", "check_result"]
    (apply2 (.function .scalarChecked) signed signed) <|
    .group <| .ite (.orElse (.eq (.field .literalAfter number) (.number 0)) (.not (.field .checkSafe checked)))
      .fullInvalid (.fullResult (.field .literalAfter number) (.field .checkBounds checked) (.number 1) (.truth true) .noReads)

def fullUnaryBody : Expr .fullResult :=
  let operand : Expr .fullResult := .variable "operand"
  let checked : Expr .check := .variable "checked"
  .locals <| .local "checked" ["scalars", ".", "check_result"]
    (.group <| .unaryCase (.variable "operator")
      (.check (.truth true) (.field .fullBounds operand))
      (.app (.function .scalarNegate) (.field .fullBounds operand))
      (.app (.function .scalarAbsolute) (.field .fullBounds operand)) .invalidCheck) <|
    .group <| .ite (.orElse (.eq (.field .fullAfter operand) (.number 0)) (.not (.field .checkSafe checked)))
      .fullInvalid (.fullDeltaBounds operand (.field .checkBounds checked))

def fullBinaryBody : Expr .fullResult :=
  let left : Expr .fullResult := .variable "left"
  let right : Expr .fullResult := .variable "right"
  let checked : Expr .check := .variable "checked"
  let apply (body : Expr (.arrow .interval (.arrow .interval .check))) :=
    apply2 body (.field .fullBounds left) (.field .fullBounds right)
  .locals <| .local "checked" ["scalars", ".", "check_result"]
    (.group <| .operatorCase (.variable "operator")
      (apply (.function .scalarAdd)) (apply (.function .scalarSubtract))
      (apply (.function .scalarMultiply)) (apply (.function .scalarDivide))
      (apply (.function .scalarModulo)) (apply (.function .scalarRemainder)) .invalidCheck) <|
    .group <| .ite (.orElse (.orElse (.orElse
      (.eq (.field .fullAfter left) (.number 0)) (.eq (.field .fullAfter right) (.number 0)))
      (.not (.field .checkSafe checked)))
      (.gt (.field .fullOperands left) (.sub .maxOperands (.field .fullOperands right))))
      .fullInvalid (.fullResult (.field .fullAfter right) (.field .checkBounds checked)
        (.add (.field .fullOperands left) (.field .fullOperands right))
        (.andThen (.field .fullStatic left) (.field .fullStatic right))
        (apply2 (.function .unionReads) (.field .fullReads left) (.field .fullReads right)))

def fullCloseBody : Expr .fullResult :=
  let value : Expr .fullResult := .variable "value"
  let after : Expr .number := .variable "after"
  .locals <| .local "after" ["literal_position"]
    (apply3 (.function .symbol) (.variable "text") (.field .fullAfter value) (.character 41)) <|
    .group <| .ite (.eq after (.number 0)) .fullInvalid (.fullDeltaAfter value after)

/-- Each equation leaves imported interval operations and the effect union
arbitrary until their own proved interpretations are supplied. -/
def fullLiteralEquation (calls : Calls) (number : ScalarLiteral.Result) (negative : Bool) : FullResult :=
  let checked := calls.scalars.checked (signedValue number.value negative) (signedValue number.value negative)
  if number.after = 0 ∨ checked.safe = false then fullInvalid
  else ⟨⟨number.after, checked.bounds, 1, true⟩, noReads⟩

def fullUnaryEquation (calls : Calls) (operand : FullResult) (operator : Nat) : FullResult :=
  let checked := if operator = 43 then ⟨true, operand.bounds⟩
    else if operator = 45 then calls.scalars.negate operand.bounds
    else if operator = 97 then calls.scalars.absolute operand.bounds
    else ⟨false, Integer.Interval.empty⟩
  if operand.after = 0 ∨ checked.safe = false then fullInvalid
  else {operand with bounds := checked.bounds}

def fullBinaryEquation (calls : Calls) (left right : FullResult) (operator : Nat) : FullResult :=
  let checked := if operator = 43 then calls.scalars.add left.bounds right.bounds
    else if operator = 45 then calls.scalars.subtract left.bounds right.bounds
    else if operator = 42 then calls.scalars.multiply left.bounds right.bounds
    else if operator = 47 then calls.scalars.divide left.bounds right.bounds
    else if operator = 109 then calls.scalars.modulo left.bounds right.bounds
    else if operator = 114 then calls.scalars.remainder left.bounds right.bounds
    else ⟨false, Integer.Interval.empty⟩
  if left.after = 0 ∨ right.after = 0 ∨ checked.safe = false ∨ left.operands > maxOperands - right.operands
  then fullInvalid else ⟨⟨right.after, checked.bounds, left.operands + right.operands,
    left.isStatic && right.isStatic⟩, calls.unionReads left.reads right.reads⟩

def fullCloseEquation (calls : Calls) (text : Source) (value : FullResult) : FullResult :=
  let after := calls.symbol text value.after 41
  if after = 0 then fullInvalid else {value with after := after}

theorem full_literal_denotation (calls : Calls) (number : ScalarLiteral.Result) (negative : Bool) :
    fullLiteralBody.eval calls ({base := {number, negative}} : FullContext).locals =
      fullLiteralEquation calls number negative := by
  dsimp +instances only [fullLiteralBody, Expr.eval, FullContext.locals, Context.locals,
    Calls.get, Field.get, apply2, Locals.set]
  simp [fullLiteralEquation, signedValue]

theorem full_unary_denotation (calls : Calls) (operand : FullResult) (operator : Nat) :
    fullUnaryBody.eval calls ({base := {operator}, operand} : FullContext).locals =
      fullUnaryEquation calls operand operator := by
  dsimp +instances only [fullUnaryBody, Expr.eval, FullContext.locals, Context.locals,
    Calls.get, Field.get, Locals.set]
  simp [fullUnaryEquation]

theorem full_binary_denotation (calls : Calls) (left right : FullResult) (operator : Nat) :
    fullBinaryBody.eval calls ({base := {operator}, left, right} : FullContext).locals =
      fullBinaryEquation calls left right operator := by
  dsimp +instances only [fullBinaryBody, Expr.eval, FullContext.locals, Context.locals,
    Calls.get, Field.get, apply2, Locals.set]
  simp [fullBinaryEquation, or_assoc]

theorem full_close_denotation (calls : Calls) (text : Source) (value : FullResult) :
    fullCloseBody.eval calls ({base := {text}, value} : FullContext).locals =
      fullCloseEquation calls text value := by
  dsimp +instances only [fullCloseBody, Expr.eval, FullContext.locals, Context.locals,
    Calls.get, Field.get, apply3, apply2, Locals.set]
  simp [fullCloseEquation]

theorem full_primitive_precedence : fullLiteralBody.wellFormed = true ∧
    fullUnaryBody.wellFormed = true ∧ fullBinaryBody.wellFormed = true ∧
    fullCloseBody.wellFormed = true := by decide +kernel

theorem full_literal_model (number : ScalarLiteral.Result) (negative : Bool) :
    fullLiteralEquation modelCalls number negative = fullLiteralResult number negative := by
  by_cases rejected : number.after = 0 ∨
      (Integer.checked ⟨signedValue number.value negative, signedValue number.value negative⟩).safe = false
  all_goals simp +instances [fullLiteralEquation, fullLiteralResult, literalResult,
    modelCalls, scalarModel, Integer.Interval.singleton, rejected, fullInvalid]

theorem full_unary_model (operand : FullResult) (operator : Nat) :
    fullUnaryEquation modelCalls operand operator = fullUnaryResult operand operator := by
  simp +instances only [fullUnaryEquation, fullUnaryResult, unaryOperatorResult, modelCalls, scalarModel]
  repeat' (first | (solve | simp_all [fullInvalid, invalid]) | split)

theorem full_binary_model (left right : FullResult) (operator : Nat) :
    fullBinaryEquation modelCalls left right operator = fullBinaryResult left right operator := by
  simp +instances only [fullBinaryEquation, fullBinaryResult, binaryResult, modelCalls, scalarModel]
  repeat' (first | (solve | simp_all [fullInvalid, invalid]) | split)

theorem full_close_model (text : Source) (value : FullResult) :
    fullCloseEquation modelCalls text value = fullCloseResult text value := by
  simp +instances only [fullCloseEquation, fullCloseResult, closeResult, modelCalls]
  repeat' (first | (solve | simp_all [fullInvalid, invalid]) | split)

/-- The complete output clauses are retained, including reset-to-Invalid on
failure and the exact fifth field on success. Input bounds are not narrowed. -/
theorem full_literal_contract (calls : Calls) (number : ScalarLiteral.Result) (negative : Bool) :
    let result := fullLiteralEquation calls number negative
    (result.after = 0 → result = fullInvalid) ∧
    (result.after ≠ 0 → result.after = number.after ∧ result.operands = 1 ∧ result.reads = noReads) := by
  dsimp only [fullLiteralEquation]
  repeat' (first | (solve | simp_all [fullInvalid, invalid]) | split)

theorem full_unary_contract (calls : Calls) (operand : FullResult) (operator : Nat) :
    let result := fullUnaryEquation calls operand operator
    (result.after = 0 → result = fullInvalid) ∧
    (result.after ≠ 0 → result.after = operand.after ∧ result.operands = operand.operands ∧
      result.reads = operand.reads) := by
  dsimp only [fullUnaryEquation]
  repeat' (first | (solve | simp_all [fullInvalid, invalid]) | split)

theorem full_binary_contract (calls : Calls) (left right : FullResult) (operator : Nat) :
    let result := fullBinaryEquation calls left right operator
    (result.after = 0 → result = fullInvalid) ∧
    (result.after ≠ 0 → result.after = right.after ∧ left.operands ≤ result.operands ∧
      right.operands ≤ result.operands ∧ result.reads = calls.unionReads left.reads right.reads) := by
  dsimp only [fullBinaryEquation]
  repeat' (first | (solve | simp_all [fullInvalid, invalid]) | split)

theorem full_close_contract (calls : Calls) (text : Source) (value : FullResult)
    (advance : calls.symbol text value.after 41 ≠ 0 →
      value.after < calls.symbol text value.after 41 ∧ calls.symbol text value.after 41 ≤ text.length + 1) :
    let result := fullCloseEquation calls text value
    (result.after = 0 → result = fullInvalid) ∧
    (result.after ≠ 0 → value.after < result.after ∧ result.after ≤ text.length + 1 ∧
      result.operands = value.operands ∧ result.reads = value.reads) := by
  dsimp only [fullCloseEquation]
  split
  · simp [fullInvalid, invalid]
  · rename_i good
    simp_all

end Silver.ScalarExpression.Native
