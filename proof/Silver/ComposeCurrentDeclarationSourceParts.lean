module

public import Silver.ScalarInitializerNativeBoolean
public import Silver.ScalarInitializerNativeTextObjects
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

namespace Silver.Compose.SourceBridge
open Silver.SourceBridge
open Silver.ScalarFunctions.Initializers

/-- The original command tree keeps its scope and precedence checks; the
current call inserts the actual catalogue and interval-valued cells through
NativeBoolean.imports and NativeBoolean.run_eq. -/
structure BooleanDeclarationTranslationFor (tokens : List String) : Prop where
  precedence : BooleanDeclarationNative.body.wellFormed = true
  scope : BooleanDeclarationNative.body.scoped {} = true
  native : NativeBoolean.Checked tokens

namespace CurrentDeclarationParts
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Each local result is later joined to a unique extraction from the complete
reviewed source. These parts alone are not authoritative source checks. -/
theorem boolean_spec :
    functionHeader "boolean_declaration_at" ";" Output.SourceShape.outputImplementationPart4 =
      some (NativeBoolean.signature ++ NativeBoolean.aspects) := by
  decide +kernel

theorem boolean_header :
    functionHeader "boolean_declaration_at" "is" Output.SourceShape.outputImplementationPart7 =
      some NativeBoolean.signature := by
  decide +kernel

theorem boolean_body :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_declaration_at"
      Output.SourceShape.outputImplementationPart7 = some NativeBoolean.bodyTokens := by
  decide +kernel

theorem character_body :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction "character_declaration_at"
      Output.SourceShape.outputImplementationPart3 = some NativeTextObjects.characterBodyTokens := by
  simp only [NativeTextObjects.characterBodyTokens, StringNative.characterDeclarationBody,
    StringNative.Body.render, StringNative.guard, StringNative.Command.list,
    List.foldr_cons, List.foldr_nil, StringNative.Command.render, StringNative.Command.renderElse]
  decide +kernel

theorem guarded_body :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction "guarded_at"
      Output.SourceShape.outputImplementationPart0 = some StringNative.guardedBody.render := by
  simp only [StringNative.guardedBody, StringNative.Body.render, StringNative.Command.render]
  decide +kernel

theorem guarded_header :
    functionHeader "guarded_at" "is" Output.SourceShape.outputImplementationPart0 =
      some StringNative.SourceChecks.guardedHeader := by
  decide +kernel

theorem guarded_spec :
    functionHeader "guarded_at" ";" Output.SourceShape.outputImplementationPart0 =
      some StringNative.SourceChecks.guardedContract := by
  decide +kernel

end CurrentDeclarationParts
end Silver.Compose.SourceBridge
