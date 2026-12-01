module

public import Silver.ScalarOutputReaderSource
public import Silver.ScalarOutputCallEffects
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarExpression.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The implementation headers and executable trees are selected uniquely
in the certified tokens of the complete Output_Profile body. -/
theorem OutputReader.actual_checked : OutputReader.Checked Source.outputBodyTokens where
  precedence := by decide +kernel
  header := by intro helper; cases helper <;> decide +kernel
  implementation := by intro helper; cases helper <;> decide +kernel

theorem OutputReadEffects.actual_checked : OutputReadEffects.Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.ScalarExpression.Native
