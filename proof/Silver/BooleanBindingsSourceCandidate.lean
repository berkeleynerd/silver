module

public import Silver.BooleanBindingsSourceChecks
public import Silver.PredicateSourceShape
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.BooleanBindings.SourceCandidate

/-! The complete Boolean-binding source predicate is checked independently
before the larger predicate-flow source composition. -/

theorem checked : SourceChecks.Checked Predicate.SourceShape.bodyTokens := by
  constructor <;> decide +kernel

end Silver.BooleanBindings.SourceCandidate
