module

public import Silver.OutputBodyCertificate
public import Silver.ScalarInitializerPrimitiveSourceChecks
public import Silver.ScalarInitializerTextBindingSource
public import Silver.ScalarInitializerNativeArrayModels
public import Silver.ScalarInitializerNativeArrayReads
public import Silver.ScalarInitializerClosedNativeSource
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! Original local declaration readers and their scalar, text and array operands.
Every extraction ranges over the complete source, including forward declarations. -/

namespace Silver.ScalarFunctions.Initializers

namespace NativeArrayModels

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

end NativeArrayModels

namespace NativeArrayReads

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

end NativeArrayReads

namespace ClosedPhysical.Source

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

end ClosedPhysical.Source

end Silver.ScalarFunctions.Initializers
