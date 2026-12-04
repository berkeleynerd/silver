module

public import Silver.OutputBodyCertificate
public import Silver.ScalarOutputTextContractsFragment
public import Silver.ScalarOutputTextWorkerFragment
public import Silver.ScalarOutputLiteralSource
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText

/-- Bind the independently interpreted atom bodies and complete contracts to
the unique declarations in the certified full output-profile source. -/
theorem Contracts.actual_checked : Contracts.Checked Source.outputBodyTokens where
  indexed := {
    header := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.indexed.header
    body := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.indexed.body }
  character := {
    header := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.character.header
    body := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.character.body }
  image := {
    header := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.image.header
    body := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.image.body }
  value := {
    header := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.value.header
    body := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.value.body
    flowHeader := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.value.flowHeader
    flowBody := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.value.flowBody }
  declarations := by
    intro h
    refine Eq.trans ?_ (Contracts.checked_fragment.declarations h)
    cases h <;> decide +kernel
  flowDeclaration := by exact Eq.trans (by decide +kernel) Contracts.checked_fragment.flowDeclaration

theorem WorkerSource.actual_checked : WorkerSource.ContractChecked Source.outputBodyTokens where
  workers := {
    stepHeader := by exact Eq.trans (by decide +kernel) WorkerSource.step_header
    step := by exact Eq.trans (by decide +kernel) WorkerSource.step_body
    tailHeader := by exact Eq.trans (by decide +kernel) WorkerSource.tail_header
    tail := by exact Eq.trans (by decide +kernel) WorkerSource.tail_body }
  stepDeclaration := by exact Eq.trans (by decide +kernel) WorkerSource.step_declaration
  tailDeclaration := by exact Eq.trans (by decide +kernel) WorkerSource.tail_declaration
  expressionDeclaration := by exact Eq.trans (by decide +kernel) WorkerSource.expression_declaration
  expressionImplementation := by exact Eq.trans (by decide +kernel) WorkerSource.expression_header

theorem LiteralSource.actual_checked : LiteralSource.Checked Source.outputBodyTokens where
  declaration := by exact Eq.trans (by decide +kernel) WorkerSource.literal_checked_fragment.declaration
  implementation := by exact Eq.trans (by decide +kernel) WorkerSource.literal_checked_fragment.implementation
  body := by exact Eq.trans (by decide +kernel) WorkerSource.literal_checked_fragment.body

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText

namespace Silver.ScalarFunctions.Initializers.ArgumentSource

theorem actual_checked : Checked Source.outputBodyTokens where
  declaration := by exact Eq.trans (by decide +kernel) Occurrence.Mixed.NativeText.WorkerSource.argument_checked_fragment.declaration
  implementation := by exact Eq.trans (by decide +kernel) Occurrence.Mixed.NativeText.WorkerSource.argument_checked_fragment.implementation
  body := by exact Eq.trans (by decide +kernel) Occurrence.Mixed.NativeText.WorkerSource.argument_checked_fragment.body

end Silver.ScalarFunctions.Initializers.ArgumentSource
