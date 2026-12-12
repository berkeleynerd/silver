module

public import Silver.OutputBodyCertificate
public import Silver.ProtectedOperationCandidate
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Resolution

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem Native.actual_checked : Native.Checked Silver.Source.outputBodyTokens where
  header := by
    refine Eq.trans ?_ Candidate.operation_checked.header
    decide +kernel
  content := by
    refine Eq.trans ?_ Candidate.operation_checked.content
    decide +kernel

theorem GetterHead.actual_checked : GetterHead.Checked Silver.Source.outputBodyTokens where
  header := by
    refine Eq.trans ?_ Candidate.getter_checked.header
    decide +kernel
  body := by
    refine Eq.trans ?_ Candidate.getter_checked.body
    decide +kernel

end Silver.Packages.ProtectedObjects.Resolution
