module

public import Silver.ApplicationPackageStateDeclaration
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageBodies.StateDeclarationSource

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The certified original Output_Profile body contains this unique expression
function with its complete signature, aggregate and Global aspect. -/
theorem actual_checked : Checked Source.outputBodyTokens where
  header := by
    refine Eq.trans ?_ fragment_checked.header
    decide +kernel
  aggregate := by
    refine Eq.trans ?_ fragment_checked.aggregate
    decide +kernel

end Silver.ApplicationPackageBodies.StateDeclarationSource
