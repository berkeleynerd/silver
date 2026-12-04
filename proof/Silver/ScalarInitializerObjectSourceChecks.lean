module

public import Silver.OutputBodyCertificate
public import Silver.ScalarInitializerNativeInteger
public import Silver.ScalarInitializerNativeBoolean
public import Silver.ScalarInitializerNativeTextObjects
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

namespace NativeInteger

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

end NativeInteger

namespace NativeBoolean

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

end NativeBoolean

namespace NativeTextObjects

theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  characterSpec := by decide +kernel
  characterHeader := by decide +kernel
  characterBody := by
    simp only [characterBodyTokens, Compose.StringNative.characterDeclarationBody,
      Compose.StringNative.Body.render, Compose.StringNative.guard, Compose.StringNative.Command.list,
      List.foldr_cons, List.foldr_nil, Compose.StringNative.Command.render, Compose.StringNative.Command.renderElse]
    decide +kernel
  stringSpec := by decide +kernel
  stringHeader := by decide +kernel
  stringBody := by decide +kernel

end NativeTextObjects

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
