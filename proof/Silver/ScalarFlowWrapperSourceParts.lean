module

public import Silver.ScalarFlowWrapperSource
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Check the Integer marker and current forwarding declarations on their source parts
before requiring their unique extraction from the complete authoritative file. -/
theorem part_checked : Checked
    (Output.SourceShape.outputImplementationPart3 ++ Output.SourceShape.outputImplementationPart4 ++
      Output.SourceShape.outputImplementationPart5) := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers
