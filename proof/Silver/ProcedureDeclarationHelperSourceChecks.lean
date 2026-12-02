module

public import Silver.ProcedureDeclarationHelperWholeSourceCandidate
public import Silver.OutputSourceBridge
public import Silver.ScalarOutputConsumerSourceChecks

@[expose] public section

namespace Silver.ProcedureDeclarationHelperSourceChecks

open ScalarFunctions.Occurrence.Mixed

/-- The unchanged parameter/frame helpers and the newly interpreted ghost
body use whole-file shape transport. The step and loop reuse their existing
authoritative catalogue-aware source checks. -/
theorem checked_source : Compose.ProcedureDeclarationNative.HelperSourceChecks.CurrentChecked Source.outputBodyTokens where
  toCoreChecked := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact ProcedureDeclarationHelperWholeSourceCandidate.checked
  prefixStep := OutputPrefix.actual_checked
  prefixModel := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact ProcedureDeclarationHelperWholeSourceCandidate.prefixModel
  prefixLoop := OutputPrefix.actual_prefix_checked

end Silver.ProcedureDeclarationHelperSourceChecks
