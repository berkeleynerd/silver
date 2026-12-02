module

public import Silver.PredicateNativeSourceChecks
public import Silver.PredicateCharacterSourceCandidate
import Silver.OutputSourceBridge
import Silver.ScalarCallConditionNativeLowerSourceChecks
import Silver.ScalarCallConditionNativeSourceChecks
import all Init.Data.Repr

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Silver.Predicate.SourceChecks.NativeShapeCandidate
open Silver.SourceBridge Native NativeSourceChecks

/-! Exact native expression, header and declaration source checks.
The final source bridge transports the reviewed shape to authoritative tokens. -/

/-- The source requirements assigned to this independent proof leaf. -/
structure Checked : Prop where
  character : ScalarFunctions.Occurrence.Mixed.ConditionNative.CharacterChecked SourceShape.bodyTokens
  conditionModels : ScalarFunctions.Occurrence.Mixed.ConditionNative.RelationModelsChecked SourceShape.bodyTokens
  conditionTail : ScalarFunctions.Occurrence.Mixed.ConditionNative.TailChecked SourceShape.bodyTokens
  validityCallWord : Source.declaration "validity_call_word" SourceShape.bodyTokens =
    some ["constant", "string", ":=", "\"input_is_valid\""]
  same_interval_header : functionHeader "same_interval" "is" SourceShape.bodyTokens = some same_interval_header
  same_interval_body : expressionDeclaration "same_interval" SourceShape.bodyTokens = some (same_interval_expression, logical_equality_aspects)
  same_path_header : functionHeader "same_path" "is" SourceShape.bodyTokens = some same_path_header
  same_path_body : expressionDeclaration "same_path" SourceShape.bodyTokens = some (same_path_expression, logical_equality_aspects)
  same_values_header : functionHeader "same_values" "is" SourceShape.bodyTokens = some same_values_header
  same_values_body : expressionDeclaration "same_values" SourceShape.bodyTokens = some (same_values_expression, logical_equality_aspects)
  same_flow_header : functionHeader "same_flow" "is" SourceShape.bodyTokens = some same_flow_header
  same_flow_body : expressionDeclaration "same_flow" SourceShape.bodyTokens = some (same_flow_expression, logical_equality_aspects)
  same_state_set_header : functionHeader "same_state_set" "is" SourceShape.bodyTokens = some same_state_set_header
  same_state_set_body : expressionDeclaration "same_state_set" SourceShape.bodyTokens = some (same_state_set_expression, logical_equality_aspects)
  same_read_effect_header : functionHeader "same_read_effect" "is" SourceShape.bodyTokens = some same_read_effect_header
  same_read_effect_body : expressionDeclaration "same_read_effect" SourceShape.bodyTokens = some (same_read_effect_expression, logical_equality_aspects)
  same_condition_header : functionHeader "same_condition" "is" SourceShape.bodyTokens = some same_condition_header
  same_condition_body : expressionDeclaration "same_condition" SourceShape.bodyTokens = some (same_condition_expression, logical_equality_aspects)
  lemma_condition_equality_impl : procedureHeader "lemma_condition_equality" "is" SourceShape.bodyTokens = some lemma_condition_equality_impl
  lemma_flow_equality_impl : procedureHeader "lemma_flow_equality" "is" SourceShape.bodyTokens = some lemma_flow_equality_impl
  valid_condition_header : functionHeader "valid_condition" "is" SourceShape.bodyTokens = some valid_condition_header
  valid_condition_body : Source.expressionBody "valid_condition" SourceShape.bodyTokens = some valid_condition_expression
  summary_of_body : qualifiedExpressionBody "summary_of" SourceShape.bodyTokens = some ((summaryBody.render.drop 1).dropLast)
  bound_of_body : qualifiedExpressionBody "bound_of" SourceShape.bodyTokens = some ((boundBody.render.drop 1).dropLast)
  binding_summary_body : qualifiedExpressionBody "binding_summary" SourceShape.bodyTokens = some ((bindingSummaryBody.render.drop 1).dropLast)
  scalar_comparison_at_body : Source.expressionBody "scalar_comparison_at" SourceShape.bodyTokens = some (comparisonBody.render)
  length_at_body : Source.expressionBody "length_at" SourceShape.bodyTokens = some (lengthBody.render)
  chain_token_body : Source.expressionBody "chain_token" SourceShape.bodyTokens = some (chainTokenBody.render)
  chain_after_body : Source.expressionBody "chain_after" SourceShape.bodyTokens = some (chainAfterBody.render)
  summary_of_impl_header : functionHeader "summary_of" "is" SourceShape.bodyTokens = some summary_of_impl_header
  bound_of_impl_header : functionHeader "bound_of" "is" SourceShape.bodyTokens = some bound_of_impl_header
  binding_summary_impl_header : functionHeader "binding_summary" "is" SourceShape.bodyTokens = some binding_summary_impl_header
  scalar_comparison_at_spec_header : functionHeader "scalar_comparison_at" ";" SourceShape.bodyTokens = some scalar_comparison_at_spec_header
  scalar_comparison_at_impl_header : functionHeader "scalar_comparison_at" "is" SourceShape.bodyTokens = some scalar_comparison_at_impl_header
  length_at_spec_header : functionHeader "length_at" ";" SourceShape.bodyTokens = some length_at_spec_header
  length_at_impl_header : functionHeader "length_at" "is" SourceShape.bodyTokens = some length_at_impl_header
  chain_token_spec_header : functionHeader "chain_token" ";" SourceShape.bodyTokens = some chain_token_spec_header
  chain_token_impl_header : functionHeader "chain_token" "is" SourceShape.bodyTokens = some chain_token_impl_header
  chain_after_spec_header : functionHeader "chain_after" ";" SourceShape.bodyTokens = some chain_after_spec_header
  chain_after_impl_header : functionHeader "chain_after" "is" SourceShape.bodyTokens = some chain_after_impl_header
  comparison_result_declaration : Lexical.SourceBridge.recordDeclaration "comparison_result" SourceShape.bodyTokens = some comparison_result_declaration
  length_result_declaration : Lexical.SourceBridge.recordDeclaration "length_result" SourceShape.bodyTokens = some length_result_declaration
  boolean_atom_after_body : Source.expressionBody "boolean_atom_after" SourceShape.bodyTokens = some (booleanAtomBody.render)
  boolean_atom_after_spec_header : functionHeader "boolean_atom_after" ";" SourceShape.bodyTokens = some boolean_atom_after_spec_header
  boolean_atom_after_impl_header : functionHeader "boolean_atom_after" "is" SourceShape.bodyTokens = some boolean_atom_after_impl_header
  chain_kind_declaration : typeDeclaration "chain_kind" SourceShape.bodyTokens = some chain_kind_declaration

private theorem native_validityCallWord : Source.declaration "validity_call_word" SourceShape.bodyTokens =
    some ["constant", "string", ":=", "\"input_is_valid\""] := by decide +kernel

private theorem native_same_interval_header : functionHeader "same_interval" "is" SourceShape.bodyTokens = some same_interval_header := by
  decide +kernel

private theorem native_same_interval_body : expressionDeclaration "same_interval" SourceShape.bodyTokens = some (same_interval_expression, logical_equality_aspects) := by
  decide +kernel

private theorem native_same_path_header : functionHeader "same_path" "is" SourceShape.bodyTokens = some same_path_header := by
  decide +kernel

private theorem native_same_path_body : expressionDeclaration "same_path" SourceShape.bodyTokens = some (same_path_expression, logical_equality_aspects) := by
  decide +kernel

private theorem native_same_values_header : functionHeader "same_values" "is" SourceShape.bodyTokens = some same_values_header := by
  decide +kernel

private theorem native_same_values_body : expressionDeclaration "same_values" SourceShape.bodyTokens = some (same_values_expression, logical_equality_aspects) := by
  decide +kernel

private theorem native_same_flow_header : functionHeader "same_flow" "is" SourceShape.bodyTokens = some same_flow_header := by
  decide +kernel

private theorem native_same_flow_body : expressionDeclaration "same_flow" SourceShape.bodyTokens = some (same_flow_expression, logical_equality_aspects) := by
  decide +kernel

private theorem native_same_condition_header : functionHeader "same_condition" "is" SourceShape.bodyTokens = some same_condition_header := by
  decide +kernel

private theorem native_same_condition_body : expressionDeclaration "same_condition" SourceShape.bodyTokens = some (same_condition_expression, logical_equality_aspects) := by
  decide +kernel

private theorem native_lemma_condition_equality_impl : procedureHeader "lemma_condition_equality" "is" SourceShape.bodyTokens = some lemma_condition_equality_impl := by
  decide +kernel

private theorem native_lemma_flow_equality_impl : procedureHeader "lemma_flow_equality" "is" SourceShape.bodyTokens = some lemma_flow_equality_impl := by
  decide +kernel

private theorem native_valid_condition_header : functionHeader "valid_condition" "is" SourceShape.bodyTokens = some valid_condition_header := by
  decide +kernel

private theorem native_valid_condition_body : Source.expressionBody "valid_condition" SourceShape.bodyTokens = some valid_condition_expression := by
  decide +kernel

private theorem native_summary_of_body : qualifiedExpressionBody "summary_of" SourceShape.bodyTokens = some ((summaryBody.render.drop 1).dropLast) := by
  simp only [summaryBody, Expr.render]
  decide +kernel

private theorem native_bound_of_body : qualifiedExpressionBody "bound_of" SourceShape.bodyTokens = some ((boundBody.render.drop 1).dropLast) := by
  simp only [boundBody, Expr.render]
  decide +kernel

private theorem native_binding_summary_body : qualifiedExpressionBody "binding_summary" SourceShape.bodyTokens = some ((bindingSummaryBody.render.drop 1).dropLast) := by
  simp only [bindingSummaryBody, Expr.render]
  decide +kernel

private theorem native_scalar_comparison_at_body : Source.expressionBody "scalar_comparison_at" SourceShape.bodyTokens = some (comparisonBody.render) := by
  simp only [comparisonBody, Expr.render]
  decide +kernel




private theorem native_length_at_body : Source.expressionBody "length_at" SourceShape.bodyTokens = some (lengthBody.render) := CharacterSourceCandidate.length_body



private theorem native_chain_token_body : Source.expressionBody "chain_token" SourceShape.bodyTokens = some (chainTokenBody.render) := by
  simp only [chainTokenBody, Expr.render]
  decide +kernel

private theorem native_chain_after_body : Source.expressionBody "chain_after" SourceShape.bodyTokens = some (chainAfterBody.render) := by
  simp only [chainAfterBody]
  decide +kernel



private theorem native_summary_of_impl_header : functionHeader "summary_of" "is" SourceShape.bodyTokens = some summary_of_impl_header := by
  decide +kernel

private theorem native_bound_of_impl_header : functionHeader "bound_of" "is" SourceShape.bodyTokens = some bound_of_impl_header := by
  decide +kernel

private theorem native_binding_summary_impl_header : functionHeader "binding_summary" "is" SourceShape.bodyTokens = some binding_summary_impl_header := by
  decide +kernel

private theorem native_scalar_comparison_at_spec_header : functionHeader "scalar_comparison_at" ";" SourceShape.bodyTokens = some scalar_comparison_at_spec_header := by
  decide +kernel

private theorem native_scalar_comparison_at_impl_header : functionHeader "scalar_comparison_at" "is" SourceShape.bodyTokens = some scalar_comparison_at_impl_header := by
  decide +kernel

private theorem native_length_at_spec_header : functionHeader "length_at" ";" SourceShape.bodyTokens = some length_at_spec_header := by
  decide +kernel

private theorem native_length_at_impl_header : functionHeader "length_at" "is" SourceShape.bodyTokens = some length_at_impl_header := by
  decide +kernel





private theorem native_chain_token_spec_header : functionHeader "chain_token" ";" SourceShape.bodyTokens = some chain_token_spec_header := by
  decide +kernel

private theorem native_chain_token_impl_header : functionHeader "chain_token" "is" SourceShape.bodyTokens = some chain_token_impl_header := by
  decide +kernel

private theorem native_chain_after_spec_header : functionHeader "chain_after" ";" SourceShape.bodyTokens = some chain_after_spec_header := by
  decide +kernel

private theorem native_chain_after_impl_header : functionHeader "chain_after" "is" SourceShape.bodyTokens = some chain_after_impl_header := by
  decide +kernel





private theorem native_comparison_result_declaration : Lexical.SourceBridge.recordDeclaration "comparison_result" SourceShape.bodyTokens = some comparison_result_declaration := by
  decide +kernel

private theorem native_length_result_declaration : Lexical.SourceBridge.recordDeclaration "length_result" SourceShape.bodyTokens = some length_result_declaration := by
  decide +kernel




private theorem native_boolean_atom_after_body : Source.expressionBody "boolean_atom_after" SourceShape.bodyTokens = some (booleanAtomBody.render) := by
  simp only [booleanAtomBody, Expr.render]
  decide +kernel

private theorem native_boolean_atom_after_spec_header : functionHeader "boolean_atom_after" ";" SourceShape.bodyTokens = some boolean_atom_after_spec_header := by
  decide +kernel

private theorem native_boolean_atom_after_impl_header : functionHeader "boolean_atom_after" "is" SourceShape.bodyTokens = some boolean_atom_after_impl_header := by
  decide +kernel







private theorem native_chain_kind_declaration : typeDeclaration "chain_kind" SourceShape.bodyTokens = some chain_kind_declaration := by
  decide +kernel

private theorem reviewed_body : Source.outputBodyTokens = SourceShape.bodyTokens :=
  Output.SourceBridge.actual_complete_shape.2.1

private theorem native_conditionModels : ScalarFunctions.Occurrence.Mixed.ConditionNative.RelationModelsChecked SourceShape.bodyTokens :=
  reviewed_body ▸ ScalarFunctions.Occurrence.Mixed.ConditionNative.actual_relation_models

private theorem native_conditionTail : ScalarFunctions.Occurrence.Mixed.ConditionNative.TailChecked SourceShape.bodyTokens :=
  reviewed_body ▸ ScalarFunctions.Occurrence.Mixed.ConditionNative.actual_tail


private theorem native_same_state_set_header : functionHeader "same_state_set" "is" SourceShape.bodyTokens = some same_state_set_header := by
  decide +kernel

private theorem native_same_state_set_body : expressionDeclaration "same_state_set" SourceShape.bodyTokens = some (same_state_set_expression, logical_equality_aspects) := by
  decide +kernel

private theorem native_same_read_effect_header : functionHeader "same_read_effect" "is" SourceShape.bodyTokens = some same_read_effect_header := by
  decide +kernel

private theorem native_same_read_effect_body : expressionDeclaration "same_read_effect" SourceShape.bodyTokens = some (same_read_effect_expression, logical_equality_aspects) := by
  decide +kernel

private theorem native_character : ScalarFunctions.Occurrence.Mixed.ConditionNative.CharacterChecked SourceShape.bodyTokens :=
  reviewed_body ▸ ScalarFunctions.Occurrence.Mixed.ConditionNative.actual_character

theorem checked : Checked where
  character := native_character
  conditionModels := native_conditionModels
  conditionTail := native_conditionTail
  validityCallWord := native_validityCallWord
  same_interval_header := native_same_interval_header
  same_interval_body := native_same_interval_body
  same_path_header := native_same_path_header
  same_path_body := native_same_path_body
  same_values_header := native_same_values_header
  same_values_body := native_same_values_body
  same_flow_header := native_same_flow_header
  same_flow_body := native_same_flow_body
  same_state_set_header := native_same_state_set_header
  same_state_set_body := native_same_state_set_body
  same_read_effect_header := native_same_read_effect_header
  same_read_effect_body := native_same_read_effect_body
  same_condition_header := native_same_condition_header
  same_condition_body := native_same_condition_body
  lemma_condition_equality_impl := native_lemma_condition_equality_impl
  lemma_flow_equality_impl := native_lemma_flow_equality_impl
  valid_condition_header := native_valid_condition_header
  valid_condition_body := native_valid_condition_body
  summary_of_body := native_summary_of_body
  bound_of_body := native_bound_of_body
  binding_summary_body := native_binding_summary_body
  scalar_comparison_at_body := native_scalar_comparison_at_body
  length_at_body := native_length_at_body
  chain_token_body := native_chain_token_body
  chain_after_body := native_chain_after_body
  summary_of_impl_header := native_summary_of_impl_header
  bound_of_impl_header := native_bound_of_impl_header
  binding_summary_impl_header := native_binding_summary_impl_header
  scalar_comparison_at_spec_header := native_scalar_comparison_at_spec_header
  scalar_comparison_at_impl_header := native_scalar_comparison_at_impl_header
  length_at_spec_header := native_length_at_spec_header
  length_at_impl_header := native_length_at_impl_header
  chain_token_spec_header := native_chain_token_spec_header
  chain_token_impl_header := native_chain_token_impl_header
  chain_after_spec_header := native_chain_after_spec_header
  chain_after_impl_header := native_chain_after_impl_header
  comparison_result_declaration := native_comparison_result_declaration
  length_result_declaration := native_length_result_declaration
  boolean_atom_after_body := native_boolean_atom_after_body
  boolean_atom_after_spec_header := native_boolean_atom_after_spec_header
  boolean_atom_after_impl_header := native_boolean_atom_after_impl_header
  chain_kind_declaration := native_chain_kind_declaration

end Silver.Predicate.SourceChecks.NativeShapeCandidate
