module

public import Silver.ProcedureCompletedEffects
public import Silver.OutputBodyCertificate

@[expose] public section

namespace Silver.ProcedureEffects.CompletedSource

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem actual : Checked Source.outputBodyTokens := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> decide +kernel

end Silver.ProcedureEffects.CompletedSource
