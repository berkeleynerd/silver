module

public import Silver.OutputSpecCertificate
public import Silver.OutputBodyCertificate
public import Silver.ScalarInitializerSingleSource
public import Silver.ScalarInitializerSingleSourceChecks
public import Silver.ApplicationPackageMainSourceChecks
public import Silver.ScalarInitializerMainDispatch
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! Bind both single-file forms, the packed Main wrapper and the declaration loop
to the unique declarations in the complete Output_Profile sources. -/

namespace Silver.ScalarFunctions.Initializers.PackageMain

theorem actual_checked : Checked Silver.Source.outputBodyTokens :=
  ApplicationPackageMain.Native.SourceChecks.actual_checked.toChecked

end Silver.ScalarFunctions.Initializers.PackageMain

namespace Silver.ScalarFunctions.Initializers.MainDispatch

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Initializers.MainDispatch
