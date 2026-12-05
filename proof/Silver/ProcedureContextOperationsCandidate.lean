module

public import Silver.ProcedureContextOperations
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

namespace Silver.Predicate.OperationLookup

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- Both original headers and the complete body use the same context, ordered
local hiding tests and optional mask as the operation lookup equations. -/
theorem checked_candidate : Checked Output.SourceShape.outputImplementation := by
  unfold Checked
  repeat' apply And.intro
  all_goals decide +kernel

end Silver.Predicate.OperationLookup
