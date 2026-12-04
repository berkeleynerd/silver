module

public import Silver.ProcedureDirectUsesSource
public import Silver.OutputSpecCertificate
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ProcedureDirectUsesSourceChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Includes the actual helper, model, executable traversal and public Static
refinement, read directly from the authoritative Output_Profile source. -/
theorem checked_source : Predicate.ProcedureDirectUsesNative.SourceChecks.Checked
    Source.outputSpecTokens Source.outputBodyTokens where
  scope := Predicate.ProcedureDirectUsesNative.checked_scope
  specHeaders := by decide +kernel
  bodyHeaders := by decide +kernel
  selected := by decide +kernel
  model := by decide +kernel
  executable := by decide +kernel

end Silver.ProcedureDirectUsesSourceChecks
