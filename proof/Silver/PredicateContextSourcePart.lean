module

public import Silver.PredicateAdapterSourceCandidate
public import Silver.PredicateSourceShape
public import Silver.SourceDeclarations
import all Init.Data.Repr

@[expose] public section

/-! Focused kernel source check, reused by the complete source candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Predicate.SourceChecks.ContextSourceParts
open Silver.SourceBridge

theorem context_of : Source.expressionBody "context_of" SourceShape.bodyTokens = some ((Adapter.contextExpr.render).drop 1).dropLast := by
  rw [Adapter.context_of_candidate]
  decide +kernel

end Silver.Predicate.SourceChecks.ContextSourceParts
