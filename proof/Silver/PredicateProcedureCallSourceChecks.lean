module

public import Silver.PredicateAssociationWholeSourceCandidate
public import Silver.PredicateProcedureCallWholeSourceCandidate
public import Silver.ScalarProcedureCallDispatchSourceChecks
public import Silver.OutputSourceBridge

@[expose] public section

namespace Silver.PredicateProcedureCallSourceChecks

structure CheckedSource (tokens : List String) : Prop extends CurrentChecked tokens where
  associations : Predicate.AssociationNative.SourceChecks.LocalChecked tokens
  target : Predicate.ProcedureCallNative.SourceChecks.TargetChecked tokens

theorem checked_source : CheckedSource Source.outputBodyTokens where
  toCurrentChecked := checked_current
  associations := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact PredicateAssociationWholeSourceCandidate.checked
  target := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact PredicateProcedureCallWholeSourceCandidate.checked

end Silver.PredicateProcedureCallSourceChecks
