module

public import Silver.PredicateSourceRequirements
public import Silver.PredicateSourceShape
public import Silver.SourceDeclarations
import all Init.Data.Repr

@[expose] public section

/-! Complete Loop_Body source equality, checked before the larger body candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Predicate.SourceChecks.LoopSourceParts
open Silver.SourceBridge

theorem loop_body : ordinaryFunction "loop_body" SourceShape.bodyTokens = some LoopNative.render := by
  rw [LoopNative.rendered_candidate]
  decide +kernel

end Silver.Predicate.SourceChecks.LoopSourceParts
