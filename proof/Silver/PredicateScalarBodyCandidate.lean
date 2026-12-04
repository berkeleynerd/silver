module

public import Silver.PredicateScalarBodySource
public import Silver.PredicateBooleanBodySource
public import Silver.PredicateBooleanArrayBodySource
public import Silver.PredicateArrayBodySource
public import Silver.PredicateSourceShape

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Silver.Predicate.ScalarBodyNative.SourceChecks

/-- Exact scalar helper bodies and headers in the reviewed output source. -/
theorem candidate_checked : Checked SourceShape.bodyTokens := by
  constructor <;> decide +kernel

end Silver.Predicate.ScalarBodyNative.SourceChecks

namespace Silver.Predicate.ArrayBodyNative.SourceChecks

/-- The complete indexed helper bodies and headers in the same reviewed source. -/
theorem candidate_checked : Checked SourceShape.bodyTokens := by
  constructor <;> decide +kernel

end Silver.Predicate.ArrayBodyNative.SourceChecks

namespace Silver.Predicate.BooleanBodyNative.SourceChecks

/-- Boolean assignment trees and exact runtime refinement contracts. -/
theorem candidate_checked : Checked SourceShape.bodyTokens := by
  constructor <;> decide +kernel

end Silver.Predicate.BooleanBodyNative.SourceChecks

namespace Silver.Predicate.BooleanArrayBodyNative.SourceChecks

/-- Boolean indexed assignment trees and verified runtime refinement contracts. -/
theorem candidate_checked : Checked SourceShape.bodyTokens := by
  constructor
  case component => constructor <;> decide +kernel
  all_goals decide +kernel

end Silver.Predicate.BooleanArrayBodyNative.SourceChecks
