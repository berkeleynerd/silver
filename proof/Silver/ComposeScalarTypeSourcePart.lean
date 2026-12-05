module

public import Silver.ComposeExpressions
public import Silver.SourceDeclarations
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

/-! Focused kernel source check, reused by the complete source candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.SourceBridge.ContextSourceParts
open Silver.SourceBridge

theorem scalar_type :
  Source.expressionBody "scalar_type_at" Output.SourceShape.outputImplementation =
    some Expressions.scalarTypeBody.render := by decide +kernel

theorem subtype_declaration :
  Source.expressionBody "subtype_declaration_at" Output.SourceShape.outputImplementation =
    some Expressions.subtypeDeclarationBody.render := by decide +kernel

end Silver.Compose.SourceBridge.ContextSourceParts
