module

public import Silver.OutputBodyCertificate
public import Silver.ScalarCallFunctionFormalsNative
public import Silver.ScalarCallInputTailSource
public import Silver.ScalarCallRoutineCatalogNative
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem RoutineCatalogNative.actual_checked : RoutineCatalogNative.Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem FunctionHeadNative.actual_checked : FunctionHeadNative.Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem FunctionHeadNative.actual_formals_checked : FunctionHeadNative.FormalsChecked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem NativeArguments.actual_contracts_checked : NativeArguments.ContractsChecked Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed
