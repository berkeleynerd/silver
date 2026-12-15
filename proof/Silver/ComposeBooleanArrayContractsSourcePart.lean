module

public import Silver.ComposeBooleanArraySource
public import Silver.ScalarInitializerArrayContractNormalization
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

private theorem contracts_integerModel :
    functionHeader Kind.integer.model ";" Output.SourceShape.outputImplementation = some Kind.integer.modelContract := by
  rw [SourceNormalization.integer_model]
  kernel_exact (Eq.refl (some SourceNormalization.integerModelTokens))

private theorem contracts_integerExecutable :
    functionHeader Kind.integer.executable ";" Output.SourceShape.outputImplementation = some Kind.integer.executableContract := by
  rw [SourceNormalization.integer_executable]
  kernel_exact (Eq.refl (some SourceNormalization.integerExecutableTokens))

private theorem contracts_booleanModel :
    functionHeader Kind.boolean.model ";" Output.SourceShape.outputImplementation = some Kind.boolean.modelContract := by
  rw [SourceNormalization.boolean_model]
  kernel_exact (Eq.refl (some SourceNormalization.booleanModelTokens))

private theorem contracts_booleanExecutable :
    functionHeader Kind.boolean.executable ";" Output.SourceShape.outputImplementation = some Kind.boolean.executableContract := by
  rw [SourceNormalization.boolean_executable]
  kernel_exact (Eq.refl (some SourceNormalization.booleanExecutableTokens))

theorem candidate_contracts : NativeArrayModels.Contracts Output.SourceShape.outputImplementation where
  integerModel := contracts_integerModel
  integerExecutable := contracts_integerExecutable
  booleanModel := contracts_booleanModel
  booleanExecutable := contracts_booleanExecutable

end

end Silver.Compose.BooleanArraySource
