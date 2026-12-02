module

public import Silver.PredicateNativeScalarHelpers
public import Silver.ScalarCallConditionNativeWorkers
public import Silver.ScalarCallConditionNativeModelContractCandidate
public import Silver.ScalarCallConditionNativeRelationModel
public import Silver.ScalarCallNativeInput
public import Silver.PredicateSourceShape
import all Init.Data.Repr

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Silver.Predicate.SourceChecks.NativeHelpersCandidate
open Silver.SourceBridge Native
open ScalarFunctions.Occurrence.Mixed.ConditionNative

/-! Exact scalar-helper and native-worker source checks.
The final source bridge transports the reviewed shape to authoritative tokens. -/

/-- The source requirements assigned to this independent proof leaf. -/
structure Checked : Prop where
  scalarHelpers : Native.ScalarHelpers.Checked SourceShape.bodyTokens
  modelContracts : ScalarFunctions.Occurrence.Mixed.ConditionNative.ModelContracts.Checked SourceShape.bodyTokens
  workers : ScalarFunctions.Occurrence.Mixed.ConditionNative.Workers.Checked SourceShape.bodyTokens

private theorem native_scalarHelpers_checked : Native.ScalarHelpers.Checked SourceShape.bodyTokens := by
  constructor
  case boundsGuard =>
    unfold FlowSourceBridge.CheckedBoundsGuard
    constructor <;> decide +kernel
  all_goals decide +kernel

private theorem native_workers_checked : ScalarFunctions.Occurrence.Mixed.ConditionNative.Workers.Checked SourceShape.bodyTokens := by
  constructor
  · intro stage; cases stage <;> decide +kernel
  · intro stage; cases stage <;> decide +kernel
  · decide +kernel
  · decide +kernel

private theorem native_model_contracts_checked :
    ScalarFunctions.Occurrence.Mixed.ConditionNative.ModelContracts.Checked SourceShape.bodyTokens := by
  constructor
  · intro stage
    refine Eq.trans ?_ (ModelContracts.candidate_checked.specification stage)
    cases stage <;> decide +kernel
  · intro stage
    refine Eq.trans ?_ (ModelContracts.candidate_checked.implementation stage)
    cases stage <;> decide +kernel
  · refine Eq.trans ?_ ModelContracts.candidate_checked.tailSpecification
    decide +kernel
  · refine Eq.trans ?_ ModelContracts.candidate_checked.tailImplementation
    decide +kernel

/-- Assemble the independently checked private source proofs. -/
theorem checked : Checked where
  scalarHelpers := native_scalarHelpers_checked
  modelContracts := native_model_contracts_checked
  workers := native_workers_checked

end Silver.Predicate.SourceChecks.NativeHelpersCandidate
