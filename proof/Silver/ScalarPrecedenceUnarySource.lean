module

public import Silver.ScalarArrayAttributeNative
public import Silver.ScalarsNativeSourceBridge
public import Silver.SourceDeclarations
import all Init.Data.Repr

@[expose] public section

/-! The actual `Unary_Result` body dispatches on the operator character. Its
signed and absolute branches call the interpreted `Silver_Scalars` operations;
an unrecognized character returns `Invalid` even on a valid input summary. -/
namespace Silver.ScalarExpression.Native.UnarySource
open Silver.SourceBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
set_option backward.dsimp.instances true

def body : Expr .result :=
  let operand : Expr .result := .variable "operand"
  let bounds := Expr.field .resultBounds operand
  let checked : Expr .check := .variable "checked"
  .locals <| .local "checked" ["scalars", ".", "check_result"]
    (.group <| .unaryCase (.variable "operator") (.check (.truth true) bounds)
      (.app (.function .scalarNegate) bounds) (.app (.function .scalarAbsolute) bounds) .invalidCheck) <|
    .group <| .ite (.orElse (.eq (.field .resultAfter operand) (.number 0)) (.not (.field .checkSafe checked)))
      .invalid (.deltaBounds operand (.field .checkBounds checked))

structure Checked (tokens : List String) : Prop where
  header : functionHeader "unary_result" "is" tokens = some
    (expectedTokens "(Operand : Expression_Result; Operator : Character) return Expression_Result")
  expression : Source.expressionBody "unary_result" tokens = some body.render
  precedence : body.wellFormed = true
  scope : body.scoped [("operand", .result), ("operator", .number)] = true

/-- The reviewed body fragment is also checked before integrating the
complete package's authoritative byte certificate. -/
def reviewed : List String :=
  ["function", "unary_result", "(", "operand", ":", "expression_result", ";", "operator", ":",
   "character", ")", "return", "expression_result", "is", "(", "declare", "checked", ":",
   "constant", "scalars", ".", "check_result", ":=", "(", "case", "operator", "is", "when", "'+'",
   "=>", "(", "true", ",", "operand", ".", "bounds", ")", ",", "when", "'-'", "=>", "scalars", ".",
   "negate", "(", "operand", ".", "bounds", ")", ",", "when", "'a'", "=>", "scalars", ".",
   "absolute", "(", "operand", ".", "bounds", ")", ",", "when", "others", "=>", "scalars", ".",
   "invalid", ")", ";", "begin", "(", "if", "operand", ".", "after", "=", "0", "or", "else", "not",
   "checked", ".", "safe", "then", "invalid", "else", "(", "operand", "with", "delta", "bounds",
   "=>", "checked", ".", "bounds", ")", ")", ")", ";"]

theorem reviewed_checked : Checked reviewed := by
  constructor <;> decide +kernel

structure Interpreted (unary : Result → Nat → Result) (calls : Calls) (arithmetic : Integer.Native.Calls) : Prop where
  definition : ∀ operand operator, ResultType operand → operator < 256 →
    unary operand operator = body.eval calls ({operand, operator} : Context).locals
  negate : ∀ bounds, bounds.Bounded → calls.scalars.negate bounds = arithmetic .negate bounds
  absolute : ∀ bounds, bounds.Bounded → calls.scalars.absolute bounds = arithmetic .absolute bounds

def equation (calls : Calls) (operand : Result) (operator : Nat) : Result :=
  let checked := if operator = 43 then ⟨true, operand.bounds⟩
    else if operator = 45 then calls.scalars.negate operand.bounds
    else if operator = 97 then calls.scalars.absolute operand.bounds else ⟨false, Integer.Interval.empty⟩
  if operand.after = 0 ∨ checked.safe = false then invalid else {operand with bounds := checked.bounds}

theorem denotation (calls : Calls) (operand : Result) (operator : Nat) :
    body.eval calls ({operand, operator} : Context).locals = equation calls operand operator := by
  dsimp +instances only [body, Expr.eval, Context.locals, Calls.get, Field.get, Locals.set]
  simp [equation]

theorem model_interpreted : Interpreted unaryOperatorResult modelCalls Integer.Native.Function.eval where
  definition := by intro operand operator _ _; rw [denotation]; rfl
  negate _ _ := rfl
  absolute _ _ := rfl

theorem interpreted_unary (unary : Result → Nat → Result) (calls : Calls) (arithmetic : Integer.Native.Calls)
    (source : Interpreted unary calls arithmetic) (scalars : Integer.NativeSourceBridge.InterpretedSource arithmetic)
    (operand : Result) (operator : Nat) (typed : ResultType operand) (character : operator < 256) :
    unary operand operator = unaryOperatorResult operand operator := by
  rw [source.definition operand operator typed character, denotation]
  let finish (negative absolute : Integer.CheckResult) :=
    let checked := if operator = 43 then ⟨true, operand.bounds⟩
      else if operator = 45 then negative else if operator = 97 then absolute else ⟨false, Integer.Interval.empty⟩
    if operand.after = 0 ∨ checked.safe = false then invalid else {operand with bounds := checked.bounds}
  change finish (calls.scalars.negate operand.bounds) (calls.scalars.absolute operand.bounds) =
    finish (Integer.checkedNegate operand.bounds) (Integer.checkedAbsolute operand.bounds)
  have negated := (source.negate _ typed.2.1).trans (congrFun
    (Integer.NativeSourceBridge.interpreted_functions arithmetic scalars .negate) operand.bounds)
  have absolute := (source.absolute _ typed.2.1).trans (congrFun
    (Integer.NativeSourceBridge.interpreted_functions arithmetic scalars .absolute) operand.bounds)
  exact (congrArg (fun value => finish value (calls.scalars.absolute operand.bounds)) negated).trans
    (congrArg (finish (Integer.checkedNegate operand.bounds)) absolute)

end Silver.ScalarExpression.Native.UnarySource
