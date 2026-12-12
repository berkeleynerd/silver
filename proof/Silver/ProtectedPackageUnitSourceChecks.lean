module

public import Silver.ProtectedPackageUnitCandidate
public import Silver.ApplicationPackageStateDeclarationSourceChecks
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageUnit
open ApplicationPackageBodies

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Each unique declaration is selected directly from the certified original
Output_Profile unit. The protected and ordinary object paths share the same
State_Declaration implementation and the same full object-result type. -/
theorem actual_checked : Checked Source.outputBodyTokens where
  header := by
    refine Eq.trans ?_ Candidate.header
    decide +kernel
  code := by
    refine Eq.trans ?_ Candidate.code
    decide +kernel
  protectedBody := {
    declaration := by
      refine Eq.trans ?_ Candidate.protected_checked.declaration
      decide +kernel
    body := by
      refine Eq.trans ?_ Candidate.protected_checked.body
      decide +kernel }
  stateRow := StateDeclarationSource.actual_checked

end Silver.Packages.ProtectedObjects.PackageUnit
