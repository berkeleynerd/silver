module

public import Silver.ScalarCallOutputPrefixModelPart
import all Init.Data.Repr

@[expose] public section

namespace Silver.ProcedureDeclarationHelperWholeSourceCandidate.Parts
open Silver.SourceBridge Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

theorem prefixModelDeclaration :
    functionHeader "procedure_prefix_model" ";" Output.SourceShape.outputImplementation = some declaration :=
  Eq.trans (by decide +kernel) part_checked.modelSpec

theorem prefixModelImplementation :
    functionHeader "procedure_prefix_model" "is" Output.SourceShape.outputImplementation = some signature :=
  Eq.trans (by decide +kernel) part_checked.modelImpl

theorem prefixModelBody :
    expressionDeclaration "procedure_prefix_model" Output.SourceShape.outputImplementation =
      some (implementation.render, []) :=
  Eq.trans (by decide +kernel) part_checked.modelBody

end Silver.ProcedureDeclarationHelperWholeSourceCandidate.Parts
