module

public import Silver.ComposeExpressions
public import Silver.ReviewedOutputShape
public import Silver.SourceLexer
import all Init.Data.Repr

@[expose] public section

namespace Silver.Compose.SourceBridge

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
theorem addBinding_source :
    Source.expressionBody "add_binding" Output.SourceShape.outputImplementation =
      some (Expressions.addBindingBody.render.drop 1 |>.dropLast) := by decide +kernel

end Silver.Compose.SourceBridge
