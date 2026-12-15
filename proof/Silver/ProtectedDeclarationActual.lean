module

public import Silver.OutputBodyCertificate
public import Silver.ProtectedSpecificationExtraction
meta import Silver.CertificateWitness

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Both the specification and executable statements are selected from the
complete tokenization of the compiler unit containing Protected_Spec_At. -/
theorem actual_source : Checked Source.outputBodyTokens := by
  kernel_exact Extraction.declaration_checked

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
