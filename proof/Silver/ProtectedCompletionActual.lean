module

public import Silver.ProtectedCompletionCandidate
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Select the unique original completion procedure from the complete checked
compiler unit. The focused candidate is only an intermediate token equality. -/
theorem actual_checked : Checked Source.outputBodyTokens where
  header := by
    refine Eq.trans ?_ Candidate.checked.header
    decide +kernel
  body := by
    refine Eq.trans ?_ Candidate.checked.body
    decide +kernel

end Silver.Packages.ProtectedObjects.Completion.Native
