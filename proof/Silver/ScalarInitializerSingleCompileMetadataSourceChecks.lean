module

public import Silver.ScalarInitializerSingleCompileSelectors
public import Silver.OutputSpecCertificate
public import Silver.OutputBodyCertificate
public import Silver.ProcedureDirectUsesSourceBridge
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem actual_metadata_checked : MetadataChecked Source.outputSpecTokens Source.outputBodyTokens where
  functionModel := by decide +kernel
  procedureModel := by decide +kernel
  functions := by decide +kernel
  procedures := by decide +kernel
  localFunctions := by decide +kernel
  localProcedures := by decide +kernel
  directUses := Silver.ProcedureDirectUsesSourceChecks.checked_source

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
