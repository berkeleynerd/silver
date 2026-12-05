module

public import Silver.ComposeBindingSource
public import Silver.OutputSourceBridge
public import Silver.ScalarInitializerNativeTextObjects
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.SourceBridge

/-- The complete file is the tokenization of the authoritative SPARK body. -/
theorem addBinding_actual_source :
    Source.expressionBody "add_binding" Source.outputBodyTokens =
      some (Expressions.addBindingBody.render.drop 1 |>.dropLast) := by
  rw [Output.SourceBridge.actual_complete_shape.2.1]
  exact addBinding_source

end Silver.Compose.SourceBridge

namespace Silver.ScalarFunctions.Initializers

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

end Silver.ScalarFunctions.Initializers
