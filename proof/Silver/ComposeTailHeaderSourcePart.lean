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

theorem tail_header :
  functionHeader "expression_tail" ";" Output.SourceShape.outputImplementation =
    some ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.tailSpecification := by
  rw [ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization.tail_declaration]
  kernel_exact (Eq.refl (some ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization.tailSpecificationTokens))

end Silver.Compose.SourceBridge.ContextSourceParts
