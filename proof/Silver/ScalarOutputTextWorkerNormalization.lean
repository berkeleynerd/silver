module

public import Silver.ScalarOutputTextWorkerContracts
public import Silver.ScalarOutputTextWorkerLexing

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization
open SourceBridge

/-! Exact model-rendering normal forms. The lexical leaves are separately
kernel checked; these proofs only compose those leaves with the unchanged
model tree, contract and result-field rendering. -/

def stepBodyTokens : List String :=
  [
    "declare", "open_after", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",",
    "state", ".", "position", ",", "left_parenthesis", ")", ";", "atom", ":", "constant", "value_result",
    ":=", "(", "if", "state", ".", "position", "=", "0", "or", "else", "state", ".", "complete", "or",
    "else", "not", "state", ".", "need_operand", "or", "else", "open_after", "/=", "0", "then",
    "invalid_value", "else", "value_at", "(", "text", ",", "state", ".", "position", ",", "names", ",",
    "scalar_names", ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",",
    "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", "=>", "exec_context",
    ",", "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")", ")", ";", "join_after", ":",
    "constant", "literal_position", ":=", "take_token", "(", "text", ",", "state", ".", "position", ",",
    "ampersand", ")", ";", "close_after", ":", "constant", "literal_position", ":=", "take_token", "(",
    "text", ",", "state", ".", "position", ",", "right_parenthesis", ")", ";", "begin", "(", "if", "state",
    ".", "position", "=", "0", "then", "invalid_expression_state", "elsif", "state", ".", "complete",
    "then", "state", "elsif", "state", ".", "need_operand", "then", "(", "if", "open_after", "/=", "0",
    "then", "(", "state", "with", "delta", "position", "=>", "open_after", ",", "depth", "=>", "state",
    ".", "depth", "+", "1", ")", "elsif", "atom", ".", "after", "=", "0", "or", "else", "atom", ".",
    "operands", ">", "max_expression_operands", "-", "state", ".", "operands", "or", "else", "(",
    "elaborating", "and", "then", "state", ".", "dynamic_count", "=", "0", "and", "then", "not", "atom",
    ".", "dynamic_seen", "and", "then", "(", "scalars", ".", "is_empty", "(", "concatenated_first", "(",
    "state", ",", "atom", ")", ")", "or", "else", "scalars", ".", "is_empty", "(", "concatenated_last",
    "(", "state", ",", "atom", ")", ")", ")", ")", "or", "else", "atom", ".", "static_length", ">",
    "max_source_length", "-", "state", ".", "static_length", "or", "else", "atom", ".", "minimum_length",
    ">", "max_source_length", "-", "state", ".", "minimum_length", "then", "invalid_expression_state",
    "else", "(", "state", "with", "delta", "position", "=>", "atom", ".", "after", ",", "minimum_length",
    "=>", "state", ".", "minimum_length", "+", "atom", ".", "minimum_length", ",", "static_length", "=>",
    "state", ".", "static_length", "+", "atom", ".", "static_length", ",", "dynamic_count", "=>", "state",
    ".", "dynamic_count", "+", "(", "if", "atom", ".", "dynamic_seen", "then", "1", "else", "0", ")", ",",
    "operands", "=>", "state", ".", "operands", "+", "atom", ".", "operands", ",", "reads", "=>",
    "scalar_expressions", ".", "union_reads", "(", "state", ".", "reads", ",", "atom", ".", "reads", ")",
    ",", "first_index", "=>", "(", "if", "elaborating", "and", "then", "state", ".", "dynamic_count", "=",
    "0", "and", "then", "not", "atom", ".", "dynamic_seen", "then", "concatenated_first", "(", "state",
    ",", "atom", ")", "else", "scalars", ".", "singleton", "(", "1", ")", ")", ",", "last_index", "=>",
    "(", "if", "elaborating", "and", "then", "state", ".", "dynamic_count", "=", "0", "and", "then", "not",
    "atom", ".", "dynamic_seen", "then", "concatenated_last", "(", "state", ",", "atom", ")", "else",
    "scalars", ".", "singleton", "(", "0", ")", ")", ",", "named_seen", "=>", "state", ".", "named_seen",
    "or", "else", "atom", ".", "nonliteral_seen", ",", "empty_value", "=>", "state", ".", "empty_value",
    "or", "else", "atom", ".", "empty_value", ",", "need_operand", "=>", "false", ")", ")", "elsif",
    "join_after", "/=", "0", "then", "(", "state", "with", "delta", "position", "=>", "join_after", ",",
    "need_operand", "=>", "true", ")", "elsif", "close_after", "/=", "0", "and", "then", "state", ".",
    "depth", "/=", "0", "then", "(", "state", "with", "delta", "position", "=>", "close_after", ",",
    "depth", "=>", "state", ".", "depth", "-", "1", ")", "elsif", "state", ".", "depth", "=", "0", "then",
    "(", "state", "with", "delta", "complete", "=>", "true", ")", "else", "invalid_expression_state", ")"]

def stepSpecificationTokens : List String :=
  [
    "(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "state", ":",
    "expression_state", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=",
    "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false",
    ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata",
    ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".",
    "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor",
    ":=", "1", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":",
    "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=",
    "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":",
    "input_policy", ":=", "ordinary_input", ")", "return", "expression_state", "with", "global", "=>",
    "null", ",", "pre", "=>", "(", "runtime", "=>", "text", "'", "first", "=", "1", "and", "then", "text",
    "'", "length", "in", "1", "..", "max_source_length", "and", "then", "context_first", "<=", "text", "'",
    "last", "+", "1", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then",
    "valid_read_inputs", "(", "text", ",", "exec_context", ",", "facts", ",", "catalog", ")", "and",
    "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".", "first", ",", "policy", ".",
    "mask", ".", "after", ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text",
    ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",",
    "arrays", ")", "and", "then", "valid_expression_state", "(", "text", ",", "state", ")", ",", "static",
    "=>", "same_read_tables", "(", "exec_context", ",", "catalog", ",", "scalar_names", ",", "arrays", ",",
    "elaborating", ",", "declaration_count", ")", "and", "then", "(", "if", "catalog", ".", "role", "/=",
    "no_user_calls", "then", "names", "=", "exec_context", ".", "names", ")", ")", ",", "post", "=>", "(",
    "runtime", "=>", "valid_expression_state", "(", "text", ",", "expression_step", "'", "result", ")",
    "and", "then", "(", "expression_step", "'", "result", ".", "position", "=", "0", "or", "else",
    "expression_step", "'", "result", ".", "complete", "or", "else", "expression_step", "'", "result", ".",
    "position", ">", "state", ".", "position", ")", ",", "static", "=>", "(", "if", "valid_read_effect",
    "(", "catalog", ",", "policy", ".", "watch", ",", "state", ".", "reads", ")", "then",
    "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",", "expression_step", "'",
    "result", ".", "position", ",", "expression_step", "'", "result", ".", "reads", ")", ")", ")", ",",
    "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-",
    "state", ".", "position", ",", "decreases", "=>", "25", ")"]

def tailSpecificationTokens : List String :=
  [
    "(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "state", ":",
    "expression_state", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=",
    "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false",
    ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata",
    ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".",
    "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor",
    ":=", "1", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":",
    "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=",
    "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":",
    "input_policy", ":=", "ordinary_input", ")", "return", "expression_result", "with", "ghost", "=>",
    "static", ",", "global", "=>", "null", ",", "pre", "=>", "(", "runtime", "=>", "text", "'", "first",
    "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then",
    "context_first", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_names", "(", "text", ",",
    "names", ")", "and", "then", "valid_read_inputs", "(", "text", ",", "exec_context", ",", "facts", ",",
    "catalog", ")", "and", "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".",
    "first", ",", "policy", ".", "mask", ".", "after", ")", "and", "then", "scalar_expressions", ".",
    "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".",
    "valid_metadata", "(", "text", ",", "arrays", ")", "and", "then", "valid_expression_state", "(",
    "text", ",", "state", ")", ",", "static", "=>", "same_read_tables", "(", "exec_context", ",",
    "catalog", ",", "scalar_names", ",", "arrays", ",", "elaborating", ",", "declaration_count", ")",
    "and", "then", "(", "if", "catalog", ".", "role", "/=", "no_user_calls", "then", "names", "=",
    "exec_context", ".", "names", ")", ")", ",", "post", "=>", "(", "runtime", "=>", "expression_tail",
    "'", "result", ".", "after", "=", "0", "or", "else", "expression_tail", "'", "result", ".", "after",
    "in", "state", ".", "position", "..", "text", "'", "last", "+", "1", ",", "static", "=>", "(", "if",
    "state", ".", "position", "=", "0", "then", "expression_tail", "'", "result", "=",
    "invalid_expression", "elsif", "state", ".", "complete", "then", "expression_tail", "'", "result", "=",
    "(", "after", "=>", "state", ".", "position", ",", "minimum_length", "=>", "state", ".",
    "minimum_length", ",", "static_length", "=>", "state", ".", "static_length", ",", "dynamic_count",
    "=>", "state", ".", "dynamic_count", ",", "named_seen", "=>", "state", ".", "named_seen", ",",
    "empty_value", "=>", "state", ".", "empty_value", ",", "reads", "=>", "state", ".", "reads", ",",
    "first_index", "=>", "state", ".", "first_index", ",", "last_index", "=>", "state", ".", "last_index",
    ")", ")", "and", "then", "(", "if", "valid_read_effect", "(", "catalog", ",", "policy", ".", "watch",
    ",", "state", ".", "reads", ")", "then", "valid_result_reads", "(", "catalog", ",", "policy", ".",
    "watch", ",", "expression_tail", "'", "result", ".", "after", ",", "expression_tail", "'", "result",
    ".", "reads", ")", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'",
    "last", "+", "1", ")", "-", "state", ".", "position", ",", "decreases", "=>", "26", ")"]

theorem step_body : stepBody = stepBodyTokens := by
  simp only [stepBodyTokens, stepBody, stepTree, Tree.render, Tree.renderElse,
    Test.render, Update.render, passed, test_failed,
    test_complete, test_needs, test_opened, test_badAtom,
    test_joined, test_closed, test_outermost, update_invalid,
    update_unchanged, update_opened, update_operand, update_join,
    update_closed, update_complete, worker_passed, worker_stepPrefix,
    worker_stepSuffix] <;> rfl

theorem step_declaration : stepSpecification = stepSpecificationTokens := by
  simp only [stepSpecificationTokens, stepSpecification, formals, workerDomain, worker_formals,
    contract_stepResult, contract_domain, contract_stepPost] <;> rfl

theorem tail_declaration : tailSpecification = tailSpecificationTokens := by
  simp only [tailSpecificationTokens, tailSpecification, formals, workerDomain, worker_formals,
    contract_tailResult, contract_domain, contract_tailPostPrefix, contract_tailPostSuffix,
    resultTokens] <;> rfl

def expressionHeaderTokens : List String :=
  [
    "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":",
    "binding_environment", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=",
    "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false",
    ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata",
    ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".",
    "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor",
    ":=", "1", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":",
    "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=",
    "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":",
    "input_policy", ":=", "ordinary_input", ")", "return", "expression_result"]

def expressionSpecificationTokens : List String :=
  [
    "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":",
    "binding_environment", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=",
    "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false",
    ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata",
    ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".",
    "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor",
    ":=", "1", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":",
    "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=",
    "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":",
    "input_policy", ":=", "ordinary_input", ")", "return", "expression_result", "with", "global", "=>",
    "null", ",", "pre", "=>", "(", "runtime", "=>", "text", "'", "first", "=", "1", "and", "then", "text",
    "'", "length", "in", "1", "..", "max_source_length", "and", "then", "context_first", "<=", "text", "'",
    "last", "+", "1", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then",
    "valid_names", "(", "text", ",", "names", ")", "and", "then", "valid_read_inputs", "(", "text", ",",
    "exec_context", ",", "facts", ",", "catalog", ")", "and", "then", "valid_name_state", "(", "text", ",",
    "policy", ".", "mask", ".", "first", ",", "policy", ".", "mask", ".", "after", ")", "and", "then",
    "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then",
    "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", ",", "static", "=>",
    "same_read_tables", "(", "exec_context", ",", "catalog", ",", "scalar_names", ",", "arrays", ",",
    "elaborating", ",", "declaration_count", ")", "and", "then", "(", "if", "catalog", ".", "role", "/=",
    "no_user_calls", "then", "names", "=", "exec_context", ".", "names", ")", ")", ",", "post", "=>", "(",
    "static", "=>", "(", "expression_at", "'", "result", ".", "after", "=", "0", "or", "else",
    "expression_at", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text", "'", "last",
    "+", "1", ")", "and", "then", "(", "expression_at", "'", "result", "=", "expression_tail", "(", "text",
    ",", "names", ",", "(", "position", "=>", "position", ",", "minimum_length", "=>", "0", ",",
    "static_length", "=>", "0", ",", "dynamic_count", "=>", "0", ",", "operands", "=>", "0", ",", "depth",
    "=>", "0", ",", "named_seen", "=>", "false", ",", "need_operand", "=>", "true", ",", "complete", "=>",
    "false", ",", "empty_value", "=>", "false", ",", "reads", "=>", "scalar_expressions", ".", "no_reads",
    ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>",
    "scalars", ".", "singleton", "(", "0", ")", ")", ",", "scalar_names", ",", "integer_hidden", ",",
    "arrays", ",", "initials", ",", "elaborating", ",", "context_first", ",", "facts", ",",
    "declaration_count", ",", "exec_context", "=>", "exec_context", ",", "catalog", "=>", "catalog", ",",
    "policy", "=>", "policy", ")", ")", "and", "then", "valid_result_reads", "(", "catalog", ",", "policy",
    ".", "watch", ",", "expression_at", "'", "result", ".", "after", ",", "expression_at", "'", "result",
    ".", "reads", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'",
    "last", "+", "1", ")", "-", "position", ",", "decreases", "=>", "27", ")"]

theorem expression_header : expressionHeader = expressionHeaderTokens := by
  simp only [expressionHeaderTokens, expressionHeader, ValueAtom.header, expressionHeader_0, expressionHeader_1,
    expressionHeader_2, expressionHeader_3, expressionHeader_4] <;> rfl

theorem expression_declaration : expressionSpecification = expressionSpecificationTokens := by
  simp only [expressionSpecificationTokens, expressionSpecification, expressionHeader, ValueAtom.header, Contracts.domain,
    seedTokens, passed, worker_passed, expressionHeader_0,
    expressionHeader_1, expressionHeader_2, expressionHeader_3, expressionHeader_4,
    expressionDomain_0, expressionDomain_1, expressionDomain_2, expressionSeed_0,
    expressionPost_0, expressionPost_1] <;> rfl

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization
