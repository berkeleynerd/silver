module

public import Silver.ScalarCallConditionNativeTextPairs

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate ScalarExpression.Native
open NativeText.IndexedAtom (elementResult sliceResult)

/-- Indexed_At returns the prefix and all its actual Integer operands.
Both its element and slice paths reserve the prefix at the 64-operand bound. -/
theorem element_operand_count (target after : Nat) (index : IntegerOperand) (raw : FullResult)
    (count : raw.operands = index.readCount) :
    (elementResult target after raw).operands = textOperandCount (.characterAt target index) ∧
      (textOperandCount (.characterAt target index) ≤ maxExpressionOperands ↔ index.readCount < maxExpressionOperands) := by
  simp only [elementResult, textOperandCount, count, true_and]
  omega

theorem slice_operand_count (target after : Nat) (lo hi : IntegerOperand) (a b : FullResult)
    (left : a.operands = lo.readCount) (right : b.operands = hi.readCount) :
    (sliceResult target after a b).operands = textOperandCount (.slice target lo hi) ∧
      (textOperandCount (.slice target lo hi) ≤ maxExpressionOperands ↔ lo.readCount + hi.readCount < maxExpressionOperands) := by
  simp only [sliceResult, textOperandCount, left, right, true_and]
  omega

/-- The flat scanner accepts exactly the remaining operand count. The
outer count of Image and a nested call is independent of their input trees. -/
theorem text_join_budget (left right : TextTerm) (seen : textOperandCount left ≤ maxExpressionOperands) :
    textOperandCount (.concatenate left right) ≤ maxExpressionOperands ↔
      textOperandCount right ≤ maxExpressionOperands - textOperandCount left := by
  change _ + _ ≤ _ ↔ _
  omega

theorem independent_call_budget (target : Nat) (key : Key) (operand : IntegerOperand) (raw : FullResult) (after : Nat) :
    textOperandCount (.characterAt target (.call key)) = 2 ∧
      textOperandCount (.image operand) = (NativeText.ImageAtom.finish after raw).operands := ⟨rfl, rfl⟩

/-- On a parsed comparison with checked lengths, the native caps are tested
independently for each operand, before returning either flow or its reads. -/
theorem reached_text_budget {text : Source} (ctx : ParseContext) (g : Grammar text IntegerOperand)
    (kind : TextKind) (p : Nat) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (ordinary : ctx.pure = false) {v : Parsed BooleanOperand} {rel : TextRelation} {left right : LengthSummary}
    (source : (originalTextRelations ctx g kind).read p = some v) (shape : v.value.term = .textCompare rel)
    (first : rel.left.inferLength rel.names (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies)
      (model facts) = some left)
    (last : rel.right.inferLength rel.names (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies)
      (model facts) = some right) (fits : rel.op.accepts facts.path left right = true)
    (prefixes : StringPrefixes.pair ctx.elaborating kind rel (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies) (model facts) = true) :
    readTextCondition ctx g kind p facts model bodies =
      if textOperandCount rel.left ≤ maxExpressionOperands ∧ textOperandCount rel.right ≤ maxExpressionOperands then
        some ⟨v, textBranch facts rel.op left right true, textBranch facts rel.op left right false⟩ else none := by
  simp [readTextCondition, ordinary, source, shape, first, last, fits, prefixes, TextRelation.operandsFit]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
