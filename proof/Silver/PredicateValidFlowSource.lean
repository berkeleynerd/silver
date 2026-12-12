module

public import Silver.PredicateSourceShape
public import Silver.PredicateValidFlowTokens
import all Init.Data.Repr

@[expose] public section

namespace Silver.Predicate.SourceChecks.ValidFlowSource

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Check the complete body candidate's full-file selector against the separately
normalized token sequence. The caller retains its original source requirement. -/
theorem body :
    Source.expressionBody "valid_flow" SourceShape.bodyTokens = some ValidFlowTokens.tokens := by
  decide +kernel

end Silver.Predicate.SourceChecks.ValidFlowSource
