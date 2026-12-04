module

public import Silver.PredicateProcedureCallGhostSource
public import Silver.PredicateBodyWrappers
public import Silver.PredicateAdapterEnvironment
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.PredicateProcedureCallWholeSourceCandidate.Parts
open Silver.Predicate.ProcedureCallNative

theorem bodyEquality : BodyEquality.Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem application : BodyEquality.Application.Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem invalidBody : Predicate.BodyWrappers.Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem bodyEntry : Predicate.Adapter.Wrappers.Checked Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.PredicateProcedureCallWholeSourceCandidate.Parts
