module

public import Silver.ComposeBooleanArraySource
public import Silver.ScalarInitializerArraySourceNormalization
public import Silver.ReviewedOutputShape
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section

/-! Complete source-check group, reused by the composed Boolean-array candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.BooleanArraySource
open Silver.SourceBridge ScalarFunctions.Initializers

section
open NativeArrayModels

private theorem workers_integerHeader :
    functionHeader Kind.integer.executable "is" Output.SourceShape.outputImplementation = some Kind.integer.signature := by
  decide +kernel

private theorem workers_integerBody :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction Kind.integer.executable Output.SourceShape.outputImplementation = some Kind.integer.worker := by
  rw [SourceNormalization.integer_worker]
  kernel_exact (Eq.refl (some SourceNormalization.integerWorkerTokens))

private theorem workers_booleanHeader :
    functionHeader Kind.boolean.executable "is" Output.SourceShape.outputImplementation = some Kind.boolean.signature := by
  decide +kernel

private theorem workers_booleanBody :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction Kind.boolean.executable Output.SourceShape.outputImplementation = some Kind.boolean.worker := by
  rw [SourceNormalization.boolean_worker]
  kernel_exact (Eq.refl (some SourceNormalization.booleanWorkerTokens))

theorem candidate_workers : NativeArrayModels.Workers Output.SourceShape.outputImplementation where
  integerHeader := workers_integerHeader
  integerBody := workers_integerBody
  booleanHeader := workers_booleanHeader
  booleanBody := workers_booleanBody

end

end Silver.Compose.BooleanArraySource
