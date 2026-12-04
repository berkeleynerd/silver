module

public import Silver.ScalarFlowWrapperSourceParts
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

/-- Each unique complete-file extraction equals its locally checked declaration
or body. Both source facades share this transport before authoritative binding. -/
theorem reviewed_checked : Checked Output.SourceShape.outputImplementation where
  integerTypeWord := Eq.trans (by decide +kernel) part_checked.integerTypeWord
  scalarDeclaration := Eq.trans (by decide +kernel) part_checked.scalarDeclaration
  scalarImplementation := Eq.trans (by decide +kernel) part_checked.scalarImplementation
  scalarBody := Eq.trans (by decide +kernel) part_checked.scalarBody
  stringDeclaration := Eq.trans (by decide +kernel) part_checked.stringDeclaration
  stringImplementation := Eq.trans (by decide +kernel) part_checked.stringImplementation
  stringBody := Eq.trans (by decide +kernel) part_checked.stringBody

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.FlowWrappers
