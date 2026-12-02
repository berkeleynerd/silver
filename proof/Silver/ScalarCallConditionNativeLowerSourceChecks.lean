module

public import Silver.ScalarCallConditionNativeBooleanLeaf
public import Silver.ScalarCallConditionNativeCharacter
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative

set_option maxRecDepth 300000
set_option maxHeartbeats 10000000

/-- The four lower model bodies and their operand enumeration are selected
from the token stream of the complete Output_Profile implementation. -/
theorem actual_relation_models : RelationModelsChecked Source.outputBodyTokens where
  factor := by decide +kernel
  booleanRelation := by decide +kernel
  operands := by decide +kernel
  primary := by decide +kernel
  relation := by decide +kernel

theorem actual_character : CharacterChecked Source.outputBodyTokens := by
  constructor <;> decide +kernel

theorem actual_boolean_leaf : BooleanLeafChecked Source.outputBodyTokens := by
  constructor
  · constructor <;> decide +kernel
  all_goals decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
