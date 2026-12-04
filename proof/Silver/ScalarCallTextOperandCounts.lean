module

public import Silver.ScalarCallReadCounts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open Initializers

/-- Each indexed String charges its name and Integer subscript operands.
Image and function calls have independent inner readers. Parentheses
retain the original term, and concatenation adds the two source counts. -/
def textOperandCount : TextTerm → Nat
  | .literal _ | .reference _ | .argument | .image _ => 1
  | .characterAt _ index => index.readCount + 1
  | .slice _ lower upper => lower.readCount + upper.readCount + 1
  | .concatenate left right => textOperandCount left + textOperandCount right

def TextRelation.operandsFit (r : TextRelation) : Bool :=
  decide (textOperandCount r.left ≤ Compose.maxExpressionOperands ∧
    textOperandCount r.right ≤ Compose.maxExpressionOperands)

end Silver.ScalarFunctions.Occurrence
