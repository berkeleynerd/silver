module

public import Silver.ScalarCallOutputPrefixModelPart
import all Init.Data.Repr

@[expose] public section

namespace Silver.ProcedureDeclarationHelperWholeSourceCandidate.Parts
open Silver.SourceBridge Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

theorem prefixStepDeclaration :
    functionHeader "procedure_prefix_step" ";" Output.SourceShape.outputImplementation = some stepDeclaration :=
  Eq.trans (by decide +kernel) part_checked.stepSpec

end Silver.ProcedureDeclarationHelperWholeSourceCandidate.Parts
