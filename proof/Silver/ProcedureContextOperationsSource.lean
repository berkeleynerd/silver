module

public import Silver.ProcedureContextOperations
public import Silver.OutputBodyCertificate

@[expose] public section

namespace Silver.Predicate.OperationLookup

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem actual : Checked Source.outputBodyTokens := by
  unfold Checked
  repeat' apply And.intro
  all_goals decide +kernel

end Silver.Predicate.OperationLookup
