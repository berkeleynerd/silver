module

public import Silver.ScalarCallOutputPrefixModelSource
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

/-- The step declaration and complete ghost model all occur in this segment.
Their full-file selections are verified separately. -/
theorem part_checked : Checked Output.SourceShape.outputImplementationPart10 := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model
