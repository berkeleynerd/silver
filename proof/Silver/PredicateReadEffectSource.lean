module

public import Silver.PredicateNativeSourceChecks
public import Silver.PredicateSourceShape
public import Silver.PredicateProcedureCallWholeSourceParts.BodyEquality
public import Silver.OutputSourceBridge

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Predicate.ReadEffectSource
open Silver.SourceBridge NativeSourceChecks ProcedureCallNative

/-- The shared native witness retains every field of the complete read-effect
equality model, including every direct-callee slot. -/
theorem expression_model : same_read_effect_expression = BodyEquality.readRendered := by
  decide +kernel

theorem aspect_model : logical_equality_aspects = BodyEquality.sameBodyAspects := by
  decide +kernel

theorem actual_header : functionHeader "same_read_effect" "is" Source.outputBodyTokens =
    some same_read_effect_header :=
  Silver.PredicateProcedureCallWholeSourceCandidate.Parts.bodyEquality.readHeader

theorem actual_body : expressionDeclaration "same_read_effect" Source.outputBodyTokens =
    some (same_read_effect_expression, logical_equality_aspects) := by
  rw [expression_model, aspect_model]
  exact Silver.PredicateProcedureCallWholeSourceCandidate.Parts.bodyEquality.readBody

theorem reviewed_header : functionHeader "same_read_effect" "is" SourceShape.bodyTokens =
    some same_read_effect_header := by
  have same : Source.outputBodyTokens = SourceShape.bodyTokens :=
    Output.SourceBridge.actual_complete_shape.2.1
  exact same ▸ actual_header

theorem reviewed_body : expressionDeclaration "same_read_effect" SourceShape.bodyTokens =
    some (same_read_effect_expression, logical_equality_aspects) := by
  have same : Source.outputBodyTokens = SourceShape.bodyTokens :=
    Output.SourceBridge.actual_complete_shape.2.1
  exact same ▸ actual_body

/-- The authoritative expression and its complete equality semantics share the
same rendered model. No valid-record or active-slot premise is required. -/
theorem checked :
    expressionDeclaration "same_read_effect" Source.outputBodyTokens =
      some (same_read_effect_expression, logical_equality_aspects) ∧
    ∀ left right : BodyEquality.RawReadEffect,
      BodyEquality.sameReadEffect left right = decide (left = right) :=
  ⟨actual_body, BodyEquality.sameReadEffect_meaning⟩

end Silver.Predicate.ReadEffectSource
