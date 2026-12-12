module

public import Silver.ProtectedDeclarationCandidate
public import Silver.ProtectedPackageSpecificationCandidate
public import Silver.ReviewedOutputShape
meta import Silver.CertificateWitness

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Extraction

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete reviewed unit selects exactly the protected declaration whose
header and executable body are checked by the typed procedure renderer. -/
theorem declaration_checked : DeclarationNative.Checked Output.SourceShape.outputImplementation where
  literalHeader := by
    refine Eq.trans ?_ DeclarationNative.candidate_checked.literalHeader
    kernel_exact (Eq.refl (SourceBridge.functionHeader "component_literal" "is"
      DeclarationNative.declarationTokens))
  literal := by
    refine Eq.trans ?_ DeclarationNative.candidate_checked.literal
    kernel_exact (Eq.refl (Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "component_literal"
      DeclarationNative.declarationTokens))
  header := by
    refine Eq.trans ?_ DeclarationNative.candidate_checked.header
    kernel_exact (Eq.refl (SourceBridge.procedureHeader "protected_spec_at" "is"
      DeclarationNative.declarationTokens))
  body := by
    refine Eq.trans ?_ DeclarationNative.candidate_checked.body
    kernel_exact (Eq.refl (ApplicationPackageBodies.SourceChecks.ordinaryProcedure "protected_spec_at"
      DeclarationNative.declarationTokens))

/-- Both the protected and ordinary branches belong to the unique enclosing
package-specification procedure in the same complete reviewed unit. -/
theorem package_checked : Native.PackageSource Output.SourceShape.outputImplementation where
  header := by
    refine Eq.trans ?_ Native.package_candidate.header
    kernel_exact (Eq.refl (SourceBridge.procedureHeader "package_spec_at" "is" Native.packageTokens))
  body := by
    refine Eq.trans ?_ Native.package_candidate.body
    kernel_exact (Eq.refl (ApplicationPackageBodies.SourceChecks.ordinaryProcedure "package_spec_at"
      Native.packageTokens))

end Silver.Packages.ProtectedObjects.Specification.Extraction
