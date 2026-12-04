module

public import Silver.ScalarFlowBindingSource
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarExpression.FlowReader.BindingSource

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

/-- The guard and the point selector are the declarations selected from the
complete Output_Profile body. The same typed conditional defines pointModel. -/
theorem actual_checked : Checked Source.outputBodyTokens := by
  constructor
  · constructor <;> decide +kernel
  · constructor <;> decide +kernel

end Silver.ScalarExpression.FlowReader.BindingSource
