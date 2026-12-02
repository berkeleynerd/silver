module

public import Silver.ScalarOutputReaderPolicy
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarExpression.Native.OutputReader.Contracts.Policy

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

theorem actual_checked : Checked Source.outputBodyTokens where
  header := by intro h; cases h <;> decide +kernel
  expression := by intro h; cases h <;> decide +kernel

end Silver.ScalarExpression.Native.OutputReader.Contracts.Policy
