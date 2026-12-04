module

public import Silver.PredicateSourceRequirements
public import Silver.PredicateCharacterSourceCandidate
import Silver.PredicateScalarBodyCandidate
import Silver.PredicateFlowSourceCandidate
import Silver.PredicateNativeHelpersCandidate
import Silver.PredicateNativeShapeCandidate
import Silver.PredicateBodySourceCandidate

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
namespace Silver.Predicate.SourceChecks
open Silver.SourceBridge Native NativeSourceChecks

/-! The complete reviewed source shape supplies every syntactic requirement.
The final bridge proves equality with freshly certified authoritative tokens. -/

private theorem native_checked : NativeSourceChecks.Checked SourceShape.bodyTokens where
  character := NativeShapeCandidate.checked.character
  conditionModels := NativeShapeCandidate.checked.conditionModels
  conditionTail := NativeShapeCandidate.checked.conditionTail
  validityCallWord := NativeShapeCandidate.checked.validityCallWord
  chain_kind_declaration := NativeShapeCandidate.checked.chain_kind_declaration
  flow := FlowSourceCandidate.checked.flow
  readers := FlowSourceCandidate.checked.readers
  scalarHelpers := NativeHelpersCandidate.checked.scalarHelpers
  modelContracts := NativeHelpersCandidate.checked.modelContracts
  workers := NativeHelpersCandidate.checked.workers
  same_interval_header := NativeShapeCandidate.checked.same_interval_header
  same_interval_body := NativeShapeCandidate.checked.same_interval_body
  same_path_header := NativeShapeCandidate.checked.same_path_header
  same_path_body := NativeShapeCandidate.checked.same_path_body
  same_values_header := NativeShapeCandidate.checked.same_values_header
  same_values_body := NativeShapeCandidate.checked.same_values_body
  same_flow_header := NativeShapeCandidate.checked.same_flow_header
  same_flow_body := NativeShapeCandidate.checked.same_flow_body
  same_state_set_header := NativeShapeCandidate.checked.same_state_set_header
  same_state_set_body := NativeShapeCandidate.checked.same_state_set_body
  same_read_effect_header := NativeShapeCandidate.checked.same_read_effect_header
  same_read_effect_body := NativeShapeCandidate.checked.same_read_effect_body
  same_condition_header := NativeShapeCandidate.checked.same_condition_header
  same_condition_body := NativeShapeCandidate.checked.same_condition_body
  lemma_condition_equality_impl := NativeShapeCandidate.checked.lemma_condition_equality_impl
  lemma_flow_equality_impl := NativeShapeCandidate.checked.lemma_flow_equality_impl
  valid_condition_header := NativeShapeCandidate.checked.valid_condition_header
  valid_condition_body := NativeShapeCandidate.checked.valid_condition_body
  summary_of_body := NativeShapeCandidate.checked.summary_of_body
  bound_of_body := NativeShapeCandidate.checked.bound_of_body
  binding_summary_body := NativeShapeCandidate.checked.binding_summary_body
  scalar_comparison_at_body := NativeShapeCandidate.checked.scalar_comparison_at_body
  length_at_body := NativeShapeCandidate.checked.length_at_body
  boolean_atom_after_body := NativeShapeCandidate.checked.boolean_atom_after_body
  boolean_atom_after_spec_header := NativeShapeCandidate.checked.boolean_atom_after_spec_header
  boolean_atom_after_impl_header := NativeShapeCandidate.checked.boolean_atom_after_impl_header
  chain_token_body := NativeShapeCandidate.checked.chain_token_body
  chain_after_body := NativeShapeCandidate.checked.chain_after_body
  summary_of_impl_header := NativeShapeCandidate.checked.summary_of_impl_header
  bound_of_impl_header := NativeShapeCandidate.checked.bound_of_impl_header
  binding_summary_impl_header := NativeShapeCandidate.checked.binding_summary_impl_header
  scalar_comparison_at_spec_header := NativeShapeCandidate.checked.scalar_comparison_at_spec_header
  scalar_comparison_at_impl_header := NativeShapeCandidate.checked.scalar_comparison_at_impl_header
  length_at_spec_header := NativeShapeCandidate.checked.length_at_spec_header
  length_at_impl_header := NativeShapeCandidate.checked.length_at_impl_header
  chain_token_spec_header := NativeShapeCandidate.checked.chain_token_spec_header
  chain_token_impl_header := NativeShapeCandidate.checked.chain_token_impl_header
  chain_after_spec_header := NativeShapeCandidate.checked.chain_after_spec_header
  chain_after_impl_header := NativeShapeCandidate.checked.chain_after_impl_header
  comparison_result_declaration := NativeShapeCandidate.checked.comparison_result_declaration
  length_result_declaration := NativeShapeCandidate.checked.length_result_declaration

theorem candidate_checked : Checked SourceShape.specTokens SourceShape.bodyTokens where
  spec_shape := rfl
  body_shape := rfl
  native := native_checked
  booleanBindings := FlowSourceCandidate.checked.booleanBindings
  xorScanner := FlowSourceCandidate.checked.xorScanner
  booleanBodies := BooleanBodyNative.SourceChecks.candidate_checked
  booleanArrayBodies := BooleanArrayBodyNative.SourceChecks.candidate_checked
  scalarBodies := ScalarBodyNative.SourceChecks.candidate_checked
  array_helpers := ArrayBodyNative.SourceChecks.candidate_checked
  counted_bound := FlowSourceCandidate.checked.counted_bound
  counted_noInline := FlowSourceCandidate.checked.counted_noInline
  bodyWrappers := BodySourceCandidate.checked.bodyWrappers
  adapterWrappers := BodySourceCandidate.checked.adapterWrappers
  lemma_joined_flow_spec := BodySourceCandidate.checked.lemma_joined_flow_spec
  lemma_joined_flow_impl := BodySourceCandidate.checked.lemma_joined_flow_impl
  basic_body_body := BodySourceCandidate.checked.basic_body_body
  statement_body_body := BodySourceCandidate.checked.statement_body_body
  loop_body_body := BodySourceCandidate.checked.loop_body_body
  conditional_body_body := BodySourceCandidate.checked.conditional_body_body
  alternative_body_body := BodySourceCandidate.checked.alternative_body_body
  body_tail_model_body := BodySourceCandidate.checked.body_tail_model_body
  body_tail_model_spec := BodySourceCandidate.checked.body_tail_model_spec
  body_tail_model_impl := BodySourceCandidate.checked.body_tail_model_impl
  read_body_body := BodySourceCandidate.checked.read_body_body
  context_of_body := BodySourceCandidate.checked.context_of_body
  expand_body_body := BodySourceCandidate.checked.expand_body_body
  at_body_stop_body := BodySourceCandidate.checked.at_body_stop_body
  read_statements_body := BodySourceCandidate.checked.read_statements_body
  tokens_body := BodySourceCandidate.checked.tokens_body
  scan_step_body := BodySourceCandidate.checked.scan_step_body
  scan_suffix_body := BodySourceCandidate.checked.scan_suffix_body
  form_result_body := BodySourceCandidate.checked.form_result_body
  is_member_body := BodySourceCandidate.checked.is_member_body
  has_arguments_body := BodySourceCandidate.checked.has_arguments_body
  has_assignment_body := BodySourceCandidate.checked.has_assignment_body
  has_output_body := BodySourceCandidate.checked.has_output_body
  spec_tokens_spec_header := BodySourceCandidate.checked.spec_tokens_spec_header
  spec_is_member_spec_header := BodySourceCandidate.checked.spec_is_member_spec_header
  spec_has_arguments_spec_header := BodySourceCandidate.checked.spec_has_arguments_spec_header
  spec_has_assignment_spec_header := BodySourceCandidate.checked.spec_has_assignment_spec_header
  spec_has_output_spec_header := BodySourceCandidate.checked.spec_has_output_spec_header
  spec_accepts_spec_header := BodySourceCandidate.checked.spec_accepts_spec_header
  spec_uses_arguments_spec_header := BodySourceCandidate.checked.spec_uses_arguments_spec_header
  spec_uses_assignment_spec_header := BodySourceCandidate.checked.spec_uses_assignment_spec_header
  spec_uses_output_spec_header := BodySourceCandidate.checked.spec_uses_output_spec_header
  spec_spelling_spec_header := BodySourceCandidate.checked.spec_spelling_spec_header
  spec_is_word_token_spec_header := BodySourceCandidate.checked.spec_is_word_token_spec_header
  spec_is_argument_form_impl_header := BodySourceCandidate.checked.spec_is_argument_form_impl_header
  body_basic_body_spec_header := BodySourceCandidate.checked.body_basic_body_spec_header
  body_basic_body_impl_header := BodySourceCandidate.checked.body_basic_body_impl_header
  body_statement_body_spec_header := BodySourceCandidate.checked.body_statement_body_spec_header
  body_statement_body_impl_header := BodySourceCandidate.checked.body_statement_body_impl_header
  body_loop_body_spec_header := BodySourceCandidate.checked.body_loop_body_spec_header
  body_loop_body_impl_header := BodySourceCandidate.checked.body_loop_body_impl_header
  body_conditional_body_spec_header := BodySourceCandidate.checked.body_conditional_body_spec_header
  body_conditional_body_impl_header := BodySourceCandidate.checked.body_conditional_body_impl_header
  body_alternative_body_spec_header := BodySourceCandidate.checked.body_alternative_body_spec_header
  body_alternative_body_impl_header := BodySourceCandidate.checked.body_alternative_body_impl_header
  body_body_tail_spec_header := BodySourceCandidate.checked.body_body_tail_spec_header
  body_body_tail_impl_header := BodySourceCandidate.checked.body_body_tail_impl_header
  body_read_body_spec_header := BodySourceCandidate.checked.body_read_body_spec_header
  body_read_body_impl_header := BodySourceCandidate.checked.body_read_body_impl_header
  body_context_of_impl_header := BodySourceCandidate.checked.body_context_of_impl_header
  body_body_of_impl_header := BodySourceCandidate.checked.body_body_of_impl_header
  body_expand_body_impl_header := BodySourceCandidate.checked.body_expand_body_impl_header
  body_body_token_spec_header := BodySourceCandidate.checked.body_body_token_spec_header
  body_body_token_impl_header := BodySourceCandidate.checked.body_body_token_impl_header
  body_at_body_stop_spec_header := BodySourceCandidate.checked.body_at_body_stop_spec_header
  body_at_body_stop_impl_header := BodySourceCandidate.checked.body_at_body_stop_impl_header
  body_read_statements_spec_header := BodySourceCandidate.checked.body_read_statements_spec_header
  body_read_statements_impl_header := BodySourceCandidate.checked.body_read_statements_impl_header
  body_tokens_impl_header := BodySourceCandidate.checked.body_tokens_impl_header
  body_scan_step_spec_header := BodySourceCandidate.checked.body_scan_step_spec_header
  body_scan_step_impl_header := BodySourceCandidate.checked.body_scan_step_impl_header
  body_scan_suffix_spec_header := BodySourceCandidate.checked.body_scan_suffix_spec_header
  body_scan_suffix_impl_header := BodySourceCandidate.checked.body_scan_suffix_impl_header
  body_form_result_spec_header := BodySourceCandidate.checked.body_form_result_spec_header
  body_form_result_impl_header := BodySourceCandidate.checked.body_form_result_impl_header
  body_is_member_impl_header := BodySourceCandidate.checked.body_is_member_impl_header
  body_has_arguments_impl_header := BodySourceCandidate.checked.body_has_arguments_impl_header
  body_has_assignment_impl_header := BodySourceCandidate.checked.body_has_assignment_impl_header
  body_has_output_impl_header := BodySourceCandidate.checked.body_has_output_impl_header
  body_read_form_spec_header := BodySourceCandidate.checked.body_read_form_spec_header
  body_read_form_impl_header := BodySourceCandidate.checked.body_read_form_impl_header
  body_valid_context_spec_header := BodySourceCandidate.checked.body_valid_context_spec_header
  body_valid_context_impl_header := BodySourceCandidate.checked.body_valid_context_impl_header
  body_valid_body_spec_header := BodySourceCandidate.checked.body_valid_body_spec_header
  body_valid_body_impl_header := BodySourceCandidate.checked.body_valid_body_impl_header
  body_accepts_impl_header := BodySourceCandidate.checked.body_accepts_impl_header
  body_uses_arguments_impl_header := BodySourceCandidate.checked.body_uses_arguments_impl_header
  body_uses_assignment_impl_header := BodySourceCandidate.checked.body_uses_assignment_impl_header
  body_uses_output_impl_header := BodySourceCandidate.checked.body_uses_output_impl_header
  body_spelling_impl_header := BodySourceCandidate.checked.body_spelling_impl_header
  body_is_word_token_impl_header := BodySourceCandidate.checked.body_is_word_token_impl_header
  scan_result_declaration := BodySourceCandidate.checked.scan_result_declaration
  body_context_declaration := BodySourceCandidate.checked.body_context_declaration
  body_scan_declaration := BodySourceCandidate.checked.body_scan_declaration
  body_stop_declaration := BodySourceCandidate.checked.body_stop_declaration
  form_kind_declaration := BodySourceCandidate.checked.form_kind_declaration
  token_kind_declaration := BodySourceCandidate.checked.token_kind_declaration
  token_sequence_declaration := BodySourceCandidate.checked.token_sequence_declaration
  initial_scan_declaration := BodySourceCandidate.checked.initial_scan_declaration
  invalid_scan_declaration := BodySourceCandidate.checked.invalid_scan_declaration
  max_source_length_declaration := BodySourceCandidate.checked.max_source_length_declaration
  max_expression_operands_declaration := BodySourceCandidate.checked.max_expression_operands_declaration
  max_concatenations_declaration := BodySourceCandidate.checked.max_concatenations_declaration
  max_bindings_declaration := BodySourceCandidate.checked.max_bindings_declaration
  token_index_declaration := BodySourceCandidate.checked.token_index_declaration
  binding_count_declaration := BodySourceCandidate.checked.binding_count_declaration
  binding_index_declaration := BodySourceCandidate.checked.binding_index_declaration
  operand_count_declaration := BodySourceCandidate.checked.operand_count_declaration
  concatenation_count_declaration := BodySourceCandidate.checked.concatenation_count_declaration
  valid_flow_body := BodySourceCandidate.checked.valid_flow_body
  valid_flow_header := BodySourceCandidate.checked.valid_flow_header
  included_body := BodySourceCandidate.checked.included_body
  included_header := BodySourceCandidate.checked.included_header
  string_target_declaration := BodySourceCandidate.checked.string_target_declaration
  valid_context_body := BodySourceCandidate.checked.valid_context_body
  valid_body_body := BodySourceCandidate.checked.valid_body_body

end Silver.Predicate.SourceChecks
