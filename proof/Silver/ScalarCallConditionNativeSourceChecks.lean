module

public import Silver.ScalarCallConditionNativeSlots
public import Silver.ScalarReadEffectsSource
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

/-- Unique declarations in the authoritative, repaired Output_Profile body.
The wrapper certificate also checks its Ghost/Global aspects, exact read union
and conditional validity guarantee. -/
theorem actual_tail : TailChecked Source.outputBodyTokens where
  header := by decide +kernel
  body := by decide +kernel
  tail := by decide +kernel
  condition := by decide +kernel

theorem actual_workers : Workers.Checked Source.outputBodyTokens where
  specification := by intro s; cases s <;> decide +kernel
  implementation := by intro s; cases s <;> decide +kernel
  chainSpecification := by decide +kernel
  chainImplementation := by decide +kernel

/-- The scalar package supplies the physical union used by the ghost wrapper.
The complete stored output-profile bytes supply the condition model equations
and the exact procedures that refine them. -/
theorem certified_condition_tail :
    Source.lex Source.outputProfileBody = some Source.outputBodyTokens ∧
    ScalarReadEffects.SourceBridge.Checked Source.scalarExpressionSpecTokens Source.scalarExpressionBodyTokens ∧
    TailChecked Source.outputBodyTokens ∧ Workers.Checked Source.outputBodyTokens :=
  ⟨Source.outputBodyTokens_correct, ScalarReadEffects.SourceBridge.actual_checked, actual_tail, actual_workers⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
