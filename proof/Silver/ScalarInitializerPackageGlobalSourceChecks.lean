module

public import Silver.ApplicationPackageDeclarationsObjectSourceCandidate
public import Silver.OutputBodyCertificate
public import Silver.ScalarExpressionSpecCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageDeclarations
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace ObjectSourceChecks

theorem actual_checked : Checked Source.outputBodyTokens Source.scalarExpressionSpecTokens where
  object := {
    header := by
      refine Eq.trans ?_ candidate_checked.object.header
      decide +kernel
    body := by
      refine Eq.trans ?_ candidate_checked.object.body
      decide +kernel
    record := by
      refine Eq.trans ?_ candidate_checked.object.record
      decide +kernel
    invalid := by
      refine Eq.trans ?_ candidate_checked.object.invalid
      decide +kernel }
  stages := candidate_checked.stages
  constraintType := by
    refine Eq.trans ?_ candidate_checked.constraintType
    decide +kernel
  staticType := by
    refine Eq.trans ?_ candidate_checked.staticType
    decide +kernel
  scalarType := by
    refine Eq.trans ?_ candidate_checked.scalarType
    decide +kernel
  scalarDeclaration := by
    refine Eq.trans ?_ candidate_checked.scalarDeclaration
    decide +kernel
  scalarSpecialization := by
    refine Eq.trans ?_ candidate_checked.scalarSpecialization
    decide +kernel

end ObjectSourceChecks

end Silver.ApplicationPackageDeclarations
