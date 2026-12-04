module

public import Silver.ComposeExpressions
public import Silver.ReviewedOutputShape
public import Silver.SourceDeclarations
import all Init.Data.Repr

@[expose] public section

namespace Silver.Compose.SourceBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem workTail_source :
    Source.expressionBody "work_tail" Output.SourceShape.outputImplementation = some Expressions.workTailBody.render := by
  decide +kernel

end Silver.Compose.SourceBridge
