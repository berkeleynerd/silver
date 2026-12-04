module

public import Silver.ScalarOutputReaderContracts
public import Silver.ScalarOutputGroupContextSourceChecks
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.Contracts

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

/-- The twelve forward contracts and both declarations and implementation of
Binary_After are selected in the token stream of the complete Ada file. -/
theorem actual_checked : Checked Source.outputBodyTokens where
  position := by intro h; cases h <;> decide +kernel
  value := by intro h; cases h <;> decide +kernel
  binary := {
    declaration := by decide +kernel
    header := by decide +kernel
    implementation := by
      simp only [BinaryAfterSource.body, BinaryAfterSource.Expr.render, BinaryAfterSource.Expr.render.renderElse]
      decide +kernel }

end Silver.ScalarExpression.Native.OutputReader.Contracts
