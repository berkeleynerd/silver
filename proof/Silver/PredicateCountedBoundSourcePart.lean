module

public import Silver.ScalarControlCounted
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

namespace Silver.Predicate.SourceChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The catalogue-aware bound wrapper is checked locally before its unique
extraction from the complete reviewed and then authoritative source. -/
theorem counted_bound_part :
    ScalarFunctions.Occurrence.Mixed.ControlNative.Counted.Checked
      Output.SourceShape.outputImplementationPart5 := by
  constructor <;> decide +kernel

end Silver.Predicate.SourceChecks
