module

public import Silver.ApplicationPackageCallsValidityCandidate
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageCalls.ValidityNative

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  includedHeader := by
    refine Eq.trans ?_ candidate_checked.includedHeader
    decide +kernel
  includedBody := by
    refine Eq.trans ?_ candidate_checked.includedBody
    decide +kernel
  flowHeader := by
    refine Eq.trans ?_ candidate_checked.flowHeader
    decide +kernel
  flowBody := by
    refine Eq.trans ?_ candidate_checked.flowBody
    decide +kernel
  bodySpecification := by
    refine Eq.trans ?_ candidate_checked.bodySpecification
    decide +kernel
  bodyHeader := by
    refine Eq.trans ?_ candidate_checked.bodyHeader
    decide +kernel
  bodyBody := by
    refine Eq.trans ?_ candidate_checked.bodyBody
    decide +kernel

end Silver.ApplicationPackageCalls.ValidityNative
