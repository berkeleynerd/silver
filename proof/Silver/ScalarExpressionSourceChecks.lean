module

public import Silver.ScalarExpressionPackageSource
public import Silver.ScalarFlowBindingSourceChecks
public import Silver.ScalarExpressionSourceShape
public import Silver.ScalarOutputReaderSourceChecks
public import Silver.ScalarOutputReaderContractSourceChecks
public import Silver.ScalarOutputReaderPolicySourceChecks
public import Silver.ScalarOutputConsumerSourceChecks
public import Silver.ScalarCallConditionNativeIntegerContracts
import all Init.Data.Repr

@[expose] public section

/-! Current source correspondence spans the retained scalar package and the
relocated physical reader in Output_Profile. The checked trees retain both
masks, physical interval cells, flow, catalogue, watch and every result field.
Their public no-call projection is a separately proved call-site specialization. -/
namespace Silver.ScalarExpression.SourceChecks

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

structure CheckedSource : Prop where
  shape : Source.scalarExpressionSpecTokens = SourceShape.spec ∧
    Source.scalarExpressionBodyTokens = SourceShape.body
  package : PackageSource.Checked Source.scalarExpressionSpecTokens Source.scalarExpressionBodyTokens
  output : Native.OutputReader.Checked Source.outputBodyTokens
  groups : Native.OutputReader.GroupSource.Checked Source.outputBodyTokens
  signed : Native.OutputReader.SignedSource.Checked Source.outputBodyTokens
  arrayAtom : Native.OutputReader.ArrayAtom.Checked Source.outputBodyTokens
  atom : Native.OutputReader.AtomSource.Checked Source.outputBodyTokens
  effects : Native.OutputReadEffects.Checked Source.outputBodyTokens
  workers : Native.OutputReader.TailContracts.Checked Source.outputBodyTokens
  bindings : FlowReader.BindingSource.Checked Source.outputBodyTokens
  contracts : Native.OutputReader.Contracts.Checked Source.outputBodyTokens
  readPolicy : Native.OutputReader.Contracts.Policy.Checked Source.outputBodyTokens
  groupContracts : ScalarFunctions.Occurrence.Mixed.GroupScan.Native.Contracts.Checked Source.outputBodyTokens

/-- Every current helper is checked against its authoritative full-file token
stream. Removed scalar-package reader bodies are not retained as source claims. -/
theorem checked_source : CheckedSource where
  shape := by constructor <;> decide +kernel
  package := PackageSource.actual_checked
  output := Native.OutputReader.actual_checked
  groups := Native.OutputReader.GroupSource.actual_checked
  signed := Native.OutputReader.SignedSource.actual_checked
  arrayAtom := Native.OutputReader.ArrayAtom.actual_checked
  atom := Native.OutputReader.AtomSource.actual_checked
  effects := Native.OutputReadEffects.actual_checked
  workers := by constructor <;> intro worker <;> cases worker <;> decide +kernel
  bindings := FlowReader.BindingSource.actual_checked
  contracts := Native.OutputReader.Contracts.actual_checked
  readPolicy := Native.OutputReader.Contracts.Policy.actual_checked
  groupContracts := ScalarFunctions.Occurrence.Mixed.GroupScan.Native.Contracts.actual_checked

end Silver.ScalarExpression.SourceChecks
