module

public import Silver.ScalarCallConditionNativeBooleanLeaf
public import Silver.ScalarCallConditionNativeCharacter
public import Silver.ScalarCallConditionLowerNormalization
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
  primary := by
    rw [Normalization.primary_body]
    decide +kernel
  relation := by
    rw [Normalization.relation_body]
    decide +kernel

theorem actual_character : CharacterChecked Source.outputBodyTokens where
  declaration := by
    rw [Normalization.character_spec]
    decide +kernel
  implementation := by
    rw [Normalization.character_header]
    decide +kernel
  body := by
    rw [Normalization.character_body]
    decide +kernel

theorem actual_boolean_leaf : BooleanLeafChecked Source.outputBodyTokens := by
  constructor
  · constructor <;> decide +kernel
  · rw [Normalization.boolean_leaf_spec]
    decide +kernel
  · rw [Normalization.boolean_leaf_header]
    decide +kernel
  · rw [Normalization.boolean_leaf_body]
    decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
