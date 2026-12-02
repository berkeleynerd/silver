module

public import Silver.ScalarCallConditionNativeScalarRelation
public import Silver.ScalarExpressionFullResult

@[expose] public section

/-! Full native arithmetic results for independently parsed mixed operands.
Call occurrence tables are joined only across disjoint original source spans.
The equations preserve rejection, operand counts, staticness and read effects. -/
namespace Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
open Compose Predicate ScalarReadEffects ScalarExpression.Native

def unaryCode : UnaryOperator → Nat
  | .positive | .grouped => 43
  | .negative => 45
  | .absolute => 97

def binaryCode : BinaryOperator → Nat
  | .add => 43
  | .subtract => 45
  | .multiply => 42
  | .divide => 47
  | .modulo => 109
  | .remainder => 114

theorem unary_projection (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (op : UnaryOperator) (v : Parsed IntegerOperand) :
    fullUnaryResult (integerResult origin bodies flow (some v)) (unaryCode op) =
      integerResult origin bodies flow (some (v.unary (IntegerOperand.unary op) v.after)) := by
  have reads : ReadEffects.complete origin (.integer (.unary op v.value.term)) v.value.entries =
      ReadEffects.complete origin (.integer v.value.term) v.value.entries := by
    rfl
  by_cases zero : v.after = 0
  · cases op <;> simp [integerResult, Parsed.unary, zero, fullUnaryResult, unaryOperatorResult,
      unaryCode, fullInvalid, ScalarExpression.invalid]
  · by_cases large : ScalarExpression.maxOperands < v.value.term.readCount
    · cases op <;> simp [integerResult, Parsed.unary, IntegerOperand.readCount, large,
        fullUnaryResult, unaryOperatorResult, unaryCode, fullInvalid, ScalarExpression.invalid]
    · cases inferred : v.value.term.infer
          (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow with
      | none =>
        cases op <;> simp [integerResult, Parsed.unary, IntegerOperand.readCount,
          IntegerOperand.infer, zero, large, inferred, fullUnaryResult, unaryOperatorResult,
          unaryCode, fullInvalid, ScalarExpression.invalid]
      | some bounds =>
        cases op <;> simp only [integerResult, Parsed.unary, IntegerOperand.readCount,
          IntegerOperand.sourceStatic, IntegerOperand.infer, zero, large, or_self,
          ↓reduceIte, inferred, Option.bind_some, UnaryOperator.infer, unaryCode,
          fullUnaryResult, unaryOperatorResult, Nat.reduceEqDiff, reads]
        all_goals try simp only [Integer.accepted]
        all_goals repeat' first
          | (solve | simp_all [fullInvalid, ScalarExpression.invalid])
          | split

theorem binary_projection {file : OriginalFile} (origin : ReadEffects.Context)
    (bodies : Bodies) (flow : Flow) (op : BinaryOperator) {p q : Nat}
    (left right : Parsed IntegerOperand) (leftPositive : left.after ≠ 0) (rightPositive : right.after ≠ 0)
    (ordered : left.after ≤ q)
    (leftSource : Facts file (callerAt origin.names) ExpressionActual.integer p left)
    (rightSource : Facts file (callerAt origin.names) ExpressionActual.integer q right) :
    fullBinaryResult (integerResult origin bodies flow (some left))
        (integerResult origin bodies flow (some right)) (binaryCode op) =
      integerResult origin bodies flow (some (left.binary (IntegerOperand.binary op) right)) := by
  obtain ⟨leftTable, rightTable⟩ := ConditionNative.scalar_pair_inference
    (callerAt origin.names) left right ordered leftSource rightSource bodies flow
  have inference : (left.binary (IntegerOperand.binary op) right).value.term.infer
      (checkAt (expressionActualOps (callerAt origin.names))
        (left.binary (IntegerOperand.binary op) right).value.entries bodies) flow =
      ((left.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) left.value.entries bodies) flow).bind
        fun a => (right.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) right.value.entries bodies) flow).bind
          fun b => Integer.accepted (op.check a b)) := by
    simp only [Parsed.binary, IntegerOperand.infer, ← leftTable, ← rightTable]
  dsimp only [Parsed.binary] at inference
  have mergedReads := binary_complete origin op left right
  dsimp only [Parsed.binary] at mergedReads
  have countLeft := left.value.term.readCount_positive
  have countRight := right.value.term.readCount_positive
  by_cases leftLarge : ScalarExpression.maxOperands < left.value.term.readCount
  · have totalLarge : ScalarExpression.maxOperands < left.value.term.readCount + right.value.term.readCount := by omega
    simp [integerResult, Parsed.binary, IntegerOperand.readCount, leftLarge, totalLarge,
      fullBinaryResult, binaryResult, fullInvalid, ScalarExpression.invalid]
  · by_cases rightLarge : ScalarExpression.maxOperands < right.value.term.readCount
    · have totalLarge : ScalarExpression.maxOperands < left.value.term.readCount + right.value.term.readCount := by omega
      simp [integerResult, Parsed.binary, IntegerOperand.readCount, rightLarge, totalLarge,
        fullBinaryResult, binaryResult, fullInvalid, ScalarExpression.invalid]
    · have capacity : (left.value.term.readCount > ScalarExpression.maxOperands - right.value.term.readCount) =
          (ScalarExpression.maxOperands < left.value.term.readCount + right.value.term.readCount) := by
        apply propext
        omega
      simp only [integerResult, Parsed.binary, inference, IntegerOperand.readCount,
        IntegerOperand.sourceStatic, leftPositive, rightPositive, leftLarge, rightLarge,
        false_or, ↓reduceIte, mergedReads]
      cases a : left.value.term.infer
          (checkAt (expressionActualOps (callerAt origin.names)) left.value.entries bodies) flow with
      | none => simp [fullBinaryResult, binaryResult, fullInvalid, ScalarExpression.invalid]
      | some lo =>
        cases b : right.value.term.infer
            (checkAt (expressionActualOps (callerAt origin.names)) right.value.entries bodies) flow with
        | none => simp [fullBinaryResult, binaryResult, fullInvalid, ScalarExpression.invalid]
        | some hi =>
          cases op <;> simp only [fullBinaryResult, binaryResult, binaryCode,
            BinaryOperator.check, Nat.reduceEqDiff, ↓reduceIte, leftPositive, rightPositive,
            false_or, capacity, Option.bind_some, Integer.accepted]
          all_goals repeat' first
            | (solve | simp_all [fullInvalid, ScalarExpression.invalid])
            | split

end Silver.ScalarFunctions.Occurrence.Mixed.IntegerNative
