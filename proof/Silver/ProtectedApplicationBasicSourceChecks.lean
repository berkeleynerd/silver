module

public import Silver.OutputBodyCertificate
public import Silver.ProtectedApplicationBasicCandidate
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  header := by
    refine Eq.trans ?_ candidate_checked.header
    decide +kernel
  body := by
    refine Eq.trans ?_ candidate_checked.body
    decide +kernel

end Silver.Packages.ProtectedObjects.ApplicationBasic
