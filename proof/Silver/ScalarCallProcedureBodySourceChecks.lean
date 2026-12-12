module

public import Silver.OutputBodyCertificate
public import Silver.ScalarCallProcedureBodyNative
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed

/-- Check the complete procedure-body source contract in one focused kernel
module. Its three source equations are the existing public contract. -/
theorem ProcedureBodyNative.actual_checked : ProcedureBodyNative.Checked Source.outputBodyTokens where
  declaration := by decide +kernel
  header := by decide +kernel
  body := by decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed
