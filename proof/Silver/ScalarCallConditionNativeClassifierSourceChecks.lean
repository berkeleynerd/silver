module

public import Silver.ScalarCallConditionNativeClassifier
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Classifier

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

/-- The complete Ada file selects this classifier's two matching headers and
the implementation whose individual exits determine the operand grammar. -/
theorem actual : Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Classifier
