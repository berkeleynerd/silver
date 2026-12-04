module

public import Silver.ScalarCallPhysicalSourceChecks
public import Silver.PredicateProcedureCallSourceChecks
public import Silver.ApplicationPackageCurrentValidity

@[expose] public section

namespace Silver.ApplicationPackageCalls
open ScalarFunctions.Occurrence.Mixed

/-- Package calls use the common local/library resolvers. The checked heads
select the catalogue entry, the argument loop records the physical reads, and
procedure payloads retain their targets, separation checks and write effects. -/
structure CheckedSource : Prop where
  functions : ConditionNative.Reached.PhysicalSource.ArgumentSources Source.outputBodyTokens
  functionCall : UserCall.Checked Source.outputBodyTokens
  functionContracts : NativeArguments.ContractsChecked Source.outputBodyTokens
  procedures : PredicateProcedureCallSourceChecks.CheckedSource Source.outputBodyTokens
  validity : ValidityNative.Checked Source.outputBodyTokens
  validityExecution : ∀ locals : ApplicationNative.Locals,
    ValidityNative.bodyExpression.eval ValidityNative.imports locals =
      ControlNative.Application.validBody (locals .source "text") (locals .parseContext "context") (locals .bodyScan "scan")

theorem checked_source : CheckedSource where
  functions := ConditionNative.Reached.PhysicalSource.actualSources.arguments
  functionCall := ConditionNative.Reached.PhysicalSource.actualSources.user
  functionContracts := ConditionNative.Reached.PhysicalSource.actualSources.callContracts
  procedures := PredicateProcedureCallSourceChecks.checked_source
  validity := ValidityNative.actual_checked
  validityExecution locals := (ControlNative.Application.checked_valid_body ValidityNative.actual_checked locals).2

end Silver.ApplicationPackageCalls
