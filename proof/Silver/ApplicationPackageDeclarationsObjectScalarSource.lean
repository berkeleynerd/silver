module

public import Silver.ApplicationPackageDeclarationsObjectSourceRequirements
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageDeclarations.ObjectSourceChecks
open SourceBridge ScalarFunctions.Initializers

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The complete result record from Silver_Scalar_Expressions. -/
def scalarCandidate : List String := [
  "type", "expression_result", "is", "record", "after", ":", "literal_position", ";", "bounds", ":", "silver_scalars", ".", "interval", ";", "operands", ":",
  "operand_count", ";", "static", ":", "boolean", ";", "reads", ":", "read_effect", ";", "end", "record", ";"
]

theorem scalar_record_source :
    Silver.Lexical.SourceBridge.recordDeclaration "expression_result" scalarCandidate = some scalarRecord := by decide +kernel

end Silver.ApplicationPackageDeclarations.ObjectSourceChecks
