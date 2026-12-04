module

public import Silver.ScalarExpressionFullPrimitives
public import Silver.ScalarReadEffectsSource
public import Silver.ScalarArrayAttributeNative
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarExpression.Native.FullPrimitiveSource
open Silver.SourceBridge Silver.Lexical.SourceBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def literalSignature := expectedTokens "(Number : Silver_Scalar_Literals.Literal_Result; Negative : Boolean) return Expression_Result"
def literalContract := expectedTokens "(Number : Silver_Scalar_Literals.Literal_Result; Negative : Boolean) return Expression_Result with Post => (Runtime => Literal_Result'Result.After = 0 or else (Literal_Result'Result.After = Number.After and then Literal_Result'Result.Operands = 1), Static => (if Literal_Result'Result.After = 0 then Literal_Result'Result = Invalid else Literal_Result'Result.Reads = No_Reads))"

def unarySignature := expectedTokens "(Operand : Expression_Result; Operator : Character) return Expression_Result"
def unaryContract := expectedTokens "(Operand : Expression_Result; Operator : Character) return Expression_Result with Post => (Runtime => Unary_Result'Result.After = 0 or else (Unary_Result'Result.After = Operand.After and then Unary_Result'Result.Operands = Operand.Operands), Static => (if Unary_Result'Result.After = 0 then Unary_Result'Result = Invalid else Unary_Result'Result.Reads = Operand.Reads))"

def binarySignature := expectedTokens "(Left, Right : Expression_Result; Operator : Character) return Expression_Result"
def binaryContract := expectedTokens "(Left, Right : Expression_Result; Operator : Character) return Expression_Result with Post => (Runtime => Binary_Result'Result.After = 0 or else (Binary_Result'Result.After = Right.After and then Binary_Result'Result.Operands >= Left.Operands and then Binary_Result'Result.Operands >= Right.Operands), Static => (if Binary_Result'Result.After = 0 then Binary_Result'Result = Invalid else Binary_Result'Result.Reads = Union_Reads (Left.Reads, Right.Reads)))"

def closeSignature := expectedTokens "(Text : String; Value : Expression_Result) return Expression_Result"
def closeContract := expectedTokens "(Text : String; Value : Expression_Result) return Expression_Result with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Value.After <= Text'Last + 1, Post => (Runtime => Close_Result'Result.After = 0 or else (Close_Result'Result.After in Value.After + 1 .. Text'Last + 1 and then Close_Result'Result.Operands = Value.Operands), Static => (if Close_Result'Result.After = 0 then Close_Result'Result = Invalid else Close_Result'Result.Reads = Value.Reads))"

structure Checked (spec body : List String) : Prop where
  resultShape : recordDeclaration "expression_result" spec = some (expectedTokens
    "record After : Literal_Position; Bounds : Silver_Scalars.Interval; Operands : Operand_Count; Static : Boolean; Reads : Read_Effect; end record")
  invalidShape : Source.declaration "invalid" spec = some (expectedTokens
    "constant Expression_Result := (0, Silver_Scalars.Empty, 0, False, No_Reads)")
  effects : ScalarReadEffects.SourceBridge.Checked spec body
  literalSpec : functionHeader "literal_result" ";" spec = some literalContract
  literalBodySignature : functionHeader "literal_result" "is" body = some literalSignature
  literalBody : Source.expressionBody "literal_result" body = some fullLiteralBody.render
  literalPrecedence : fullLiteralBody.wellFormed = true
  unarySpec : functionHeader "unary_result" ";" spec = some unaryContract
  unaryBodySignature : functionHeader "unary_result" "is" body = some unarySignature
  unaryBody : Source.expressionBody "unary_result" body = some fullUnaryBody.render
  unaryPrecedence : fullUnaryBody.wellFormed = true
  binarySpec : functionHeader "binary_result" ";" spec = some binaryContract
  binaryBodySignature : functionHeader "binary_result" "is" body = some binarySignature
  binaryBody : Source.expressionBody "binary_result" body = some fullBinaryBody.render
  binaryPrecedence : fullBinaryBody.wellFormed = true
  closeSpec : functionHeader "close_result" ";" spec = some closeContract
  closeBodySignature : functionHeader "close_result" "is" body = some closeSignature
  closeBody : Source.expressionBody "close_result" body = some fullCloseBody.render
  closePrecedence : fullCloseBody.wellFormed = true
  literalScope : fullLiteralBody.scoped [("number", .literal), ("negative", .truth)] = true
  unaryScope : fullUnaryBody.scoped [("operand", .fullResult), ("operator", .number)] = true
  binaryScope : fullBinaryBody.scoped [("left", .fullResult), ("right", .fullResult), ("operator", .number)] = true
  closeScope : fullCloseBody.scoped [("text", .source), ("value", .fullResult)] = true

theorem actual_checked : Checked Source.scalarExpressionSpecTokens Source.scalarExpressionBodyTokens := by
  constructor
  all_goals first | exact ScalarReadEffects.SourceBridge.actual_checked | decide +kernel

end Silver.ScalarExpression.Native.FullPrimitiveSource
