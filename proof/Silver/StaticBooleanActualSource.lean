module

public import Silver.StaticBooleanSourceCandidate
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.BooleanElaboration.Native.SourceChecks

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  resultRecord := by
    refine Eq.trans ?_ candidate_checked.resultRecord
    decide +kernel
  invalid := by
    refine Eq.trans ?_ candidate_checked.invalid
    decide +kernel
  atomHeader := by
    refine Eq.trans ?_ candidate_checked.atomHeader
    decide +kernel
  primaryHeader := by
    refine Eq.trans ?_ candidate_checked.primaryHeader
    decide +kernel
  factorHeader := by
    refine Eq.trans ?_ candidate_checked.factorHeader
    decide +kernel
  relationHeader := by
    refine Eq.trans ?_ candidate_checked.relationHeader
    decide +kernel
  conditionSpec := by
    refine Eq.trans ?_ candidate_checked.conditionSpec
    decide +kernel
  conditionImpl := by
    refine Eq.trans ?_ candidate_checked.conditionImpl
    decide +kernel
  atomBody := by
    refine Eq.trans ?_ candidate_checked.atomBody
    decide +kernel
  primaryBody := by
    refine Eq.trans ?_ candidate_checked.primaryBody
    decide +kernel
  factorBody := by
    refine Eq.trans ?_ candidate_checked.factorBody
    decide +kernel
  relationBody := by
    refine Eq.trans ?_ candidate_checked.relationBody
    decide +kernel
  conditionBody := by
    refine Eq.trans ?_ candidate_checked.conditionBody
    decide +kernel

end Silver.BooleanElaboration.Native.SourceChecks
