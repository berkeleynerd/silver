module

public import Silver.ScalarOutputTextWorkerNormalization
public import Silver.SourceDeclarations
public import Silver.ReviewedOutputShape
meta import Silver.CertificateWitness

@[expose] public section

/-! Focused kernel source check, reused by the complete source candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.SourceBridge.ContextSourceParts
open Silver.SourceBridge

theorem expression_header :
  functionHeader "expression_at" ";" Output.SourceShape.outputImplementation =
    some ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.expressionSpecification := by
  rw [ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization.expression_declaration]
  kernel_exact (Eq.refl (some ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization.expressionSpecificationTokens))

end Silver.Compose.SourceBridge.ContextSourceParts
