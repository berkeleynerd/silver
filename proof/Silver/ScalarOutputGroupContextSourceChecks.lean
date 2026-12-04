module

public import Silver.ScalarOutputGroupMarkContracts
public import Silver.ScalarInitializerContextSource
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.GroupScan.Native.Contracts

/-- The declarations used for cursor validity, single-step progress and the
ghost recurrence are selected from the complete Output_Profile body. -/
theorem actual_checked : Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.GroupScan.Native.Contracts

namespace Silver.ScalarFunctions.Initializers.ContextSource

theorem actual_checked : Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Initializers.ContextSource
