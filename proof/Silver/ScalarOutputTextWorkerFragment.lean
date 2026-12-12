module

public import Silver.ScalarOutputTextWorkerNormalization
public import Silver.ScalarInitializerArgumentSource
public import Silver.ScalarOutputLiteralSource
import all Init.Data.Repr

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
open SourceBridge

/-! Per-helper original excerpts keep independent kernel decisions small.
The final source check binds each selector to the complete certified source. -/

def stepFragment : List String := [
  "function", "expression_step", "(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "state", ":", "expression_state", ";", "scalar_names",
  ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays",
  ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings",
  ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor", ":=", "1", ";", "facts",
  ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context",
  ":=", "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=", "ordinary_input", ")", "return",
  "expression_state", "with", "global", "=>", "null", ",", "pre", "=>", "(", "runtime", "=>", "text", "'", "first", "=", "1",
  "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "context_first", "<=", "text", "'", "last",
  "+", "1", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "valid_read_inputs", "(", "text", ",",
  "exec_context", ",", "facts", ",", "catalog", ")", "and", "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".",
  "first", ",", "policy", ".", "mask", ".", "after", ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",",
  "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", "and", "then", "valid_expression_state", "(",
  "text", ",", "state", ")", ",", "static", "=>", "same_read_tables", "(", "exec_context", ",", "catalog", ",", "scalar_names", ",", "arrays",
  ",", "elaborating", ",", "declaration_count", ")", "and", "then", "(", "if", "catalog", ".", "role", "/=", "no_user_calls", "then", "names",
  "=", "exec_context", ".", "names", ")", ")", ",", "post", "=>", "(", "runtime", "=>", "valid_expression_state", "(", "text", ",",
  "expression_step", "'", "result", ")", "and", "then", "(", "expression_step", "'", "result", ".", "position", "=", "0", "or", "else",
  "expression_step", "'", "result", ".", "complete", "or", "else", "expression_step", "'", "result", ".", "position", ">", "state", ".", "position",
  ")", ",", "static", "=>", "(", "if", "valid_read_effect", "(", "catalog", ",", "policy", ".", "watch", ",", "state", ".",
  "reads", ")", "then", "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",", "expression_step", "'", "result", ".", "position",
  ",", "expression_step", "'", "result", ".", "reads", ")", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(",
  "text", "'", "last", "+", "1", ")", "-", "state", ".", "position", ",", "decreases", "=>", "25", ")", ";",
  "function", "expression_step", "(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "state", ":", "expression_state", ";", "scalar_names",
  ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays",
  ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings",
  ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor", ":=", "1", ";", "facts",
  ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context",
  ":=", "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=", "ordinary_input", ")", "return",
  "expression_state", "is", "(", "declare", "open_after", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",", "state", ".", "position",
  ",", "left_parenthesis", ")", ";", "atom", ":", "constant", "value_result", ":=", "(", "if", "state", ".", "position", "=", "0",
  "or", "else", "state", ".", "complete", "or", "else", "not", "state", ".", "need_operand", "or", "else", "open_after", "/=", "0",
  "then", "invalid_value", "else", "value_at", "(", "text", ",", "state", ".", "position", ",", "names", ",", "scalar_names", ",", "integer_hidden",
  ",", "arrays", ",", "initials", ",", "elaborating", ",", "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", "=>", "exec_context",
  ",", "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")", ")", ";", "join_after", ":", "constant", "literal_position", ":=",
  "take_token", "(", "text", ",", "state", ".", "position", ",", "ampersand", ")", ";", "close_after", ":", "constant", "literal_position", ":=",
  "take_token", "(", "text", ",", "state", ".", "position", ",", "right_parenthesis", ")", ";", "begin", "(", "if", "state", ".",
  "position", "=", "0", "then", "invalid_expression_state", "elsif", "state", ".", "complete", "then", "state", "elsif", "state", ".", "need_operand", "then",
  "(", "if", "open_after", "/=", "0", "then", "(", "state", "with", "delta", "position", "=>", "open_after", ",", "depth", "=>",
  "state", ".", "depth", "+", "1", ")", "elsif", "atom", ".", "after", "=", "0", "or", "else", "atom", ".",
  "operands", ">", "max_expression_operands", "-", "state", ".", "operands", "or", "else", "(", "elaborating", "and", "then", "state", ".", "dynamic_count",
  "=", "0", "and", "then", "not", "atom", ".", "dynamic_seen", "and", "then", "(", "scalars", ".", "is_empty", "(", "concatenated_first",
  "(", "state", ",", "atom", ")", ")", "or", "else", "scalars", ".", "is_empty", "(", "concatenated_last", "(", "state", ",",
  "atom", ")", ")", ")", ")", "or", "else", "atom", ".", "static_length", ">", "max_source_length", "-", "state", ".", "static_length",
  "or", "else", "atom", ".", "minimum_length", ">", "max_source_length", "-", "state", ".", "minimum_length", "then", "invalid_expression_state", "else", "(", "state",
  "with", "delta", "position", "=>", "atom", ".", "after", ",", "minimum_length", "=>", "state", ".", "minimum_length", "+", "atom", ".",
  "minimum_length", ",", "static_length", "=>", "state", ".", "static_length", "+", "atom", ".", "static_length", ",", "dynamic_count", "=>", "state", ".",
  "dynamic_count", "+", "(", "if", "atom", ".", "dynamic_seen", "then", "1", "else", "0", ")", ",", "operands", "=>", "state",
  ".", "operands", "+", "atom", ".", "operands", ",", "reads", "=>", "scalar_expressions", ".", "union_reads", "(", "state", ".", "reads",
  ",", "atom", ".", "reads", ")", ",", "first_index", "=>", "(", "if", "elaborating", "and", "then", "state", ".", "dynamic_count",
  "=", "0", "and", "then", "not", "atom", ".", "dynamic_seen", "then", "concatenated_first", "(", "state", ",", "atom", ")", "else",
  "scalars", ".", "singleton", "(", "1", ")", ")", ",", "last_index", "=>", "(", "if", "elaborating", "and", "then", "state",
  ".", "dynamic_count", "=", "0", "and", "then", "not", "atom", ".", "dynamic_seen", "then", "concatenated_last", "(", "state", ",", "atom",
  ")", "else", "scalars", ".", "singleton", "(", "0", ")", ")", ",", "named_seen", "=>", "state", ".", "named_seen", "or",
  "else", "atom", ".", "nonliteral_seen", ",", "empty_value", "=>", "state", ".", "empty_value", "or", "else", "atom", ".", "empty_value", ",",
  "need_operand", "=>", "false", ")", ")", "elsif", "join_after", "/=", "0", "then", "(", "state", "with", "delta", "position", "=>",
  "join_after", ",", "need_operand", "=>", "true", ")", "elsif", "close_after", "/=", "0", "and", "then", "state", ".", "depth", "/=",
  "0", "then", "(", "state", "with", "delta", "position", "=>", "close_after", ",", "depth", "=>", "state", ".", "depth", "-",
  "1", ")", "elsif", "state", ".", "depth", "=", "0", "then", "(", "state", "with", "delta", "complete", "=>", "true",
  ")", "else", "invalid_expression_state", ")", ")", ";"]

theorem step_header : functionHeader "expression_step" "is" stepFragment = some (formals ++ ["expression_state"]) := by
  simp only [formals, Normalization.worker_formals] <;> decide +kernel

theorem step_body : Source.expressionBody "expression_step" stepFragment = some stepBody := by
  rw [Normalization.step_body] <;> decide +kernel

theorem step_declaration : functionHeader "expression_step" ";" stepFragment = some stepSpecification := by
  rw [Normalization.step_declaration] <;> decide +kernel

def tailFragment : List String := [
  "function", "expression_tail", "(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "state", ":", "expression_state", ";", "scalar_names",
  ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays",
  ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings",
  ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor", ":=", "1", ";", "facts",
  ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context",
  ":=", "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=", "ordinary_input", ")", "return",
  "expression_result", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "(", "runtime", "=>", "text",
  "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "context_first",
  "<=", "text", "'", "last", "+", "1", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then",
  "valid_read_inputs", "(", "text", ",", "exec_context", ",", "facts", ",", "catalog", ")", "and", "then", "valid_name_state", "(", "text", ",",
  "policy", ".", "mask", ".", "first", ",", "policy", ".", "mask", ".", "after", ")", "and", "then", "scalar_expressions", ".",
  "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")",
  "and", "then", "valid_expression_state", "(", "text", ",", "state", ")", ",", "static", "=>", "same_read_tables", "(", "exec_context", ",", "catalog",
  ",", "scalar_names", ",", "arrays", ",", "elaborating", ",", "declaration_count", ")", "and", "then", "(", "if", "catalog", ".", "role",
  "/=", "no_user_calls", "then", "names", "=", "exec_context", ".", "names", ")", ")", ",", "post", "=>", "(", "runtime", "=>",
  "expression_tail", "'", "result", ".", "after", "=", "0", "or", "else", "expression_tail", "'", "result", ".", "after", "in", "state",
  ".", "position", "..", "text", "'", "last", "+", "1", ",", "static", "=>", "(", "if", "state", ".", "position",
  "=", "0", "then", "expression_tail", "'", "result", "=", "invalid_expression", "elsif", "state", ".", "complete", "then", "expression_tail", "'", "result",
  "=", "(", "after", "=>", "state", ".", "position", ",", "minimum_length", "=>", "state", ".", "minimum_length", ",", "static_length", "=>",
  "state", ".", "static_length", ",", "dynamic_count", "=>", "state", ".", "dynamic_count", ",", "named_seen", "=>", "state", ".", "named_seen", ",",
  "empty_value", "=>", "state", ".", "empty_value", ",", "reads", "=>", "state", ".", "reads", ",", "first_index", "=>", "state", ".",
  "first_index", ",", "last_index", "=>", "state", ".", "last_index", ")", ")", "and", "then", "(", "if", "valid_read_effect", "(", "catalog",
  ",", "policy", ".", "watch", ",", "state", ".", "reads", ")", "then", "valid_result_reads", "(", "catalog", ",", "policy", ".",
  "watch", ",", "expression_tail", "'", "result", ".", "after", ",", "expression_tail", "'", "result", ".", "reads", ")", ")", ")",
  ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-", "state", ".",
  "position", ",", "decreases", "=>", "26", ")", ";", "function", "expression_tail", "(", "text", ":", "string", ";", "names", ":",
  "binding_environment", ";", "state", ":", "expression_state", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";",
  "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";",
  "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";",
  "context_first", ":", "cursor", ":=", "1", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions", ".",
  "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=", "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";",
  "policy", ":", "input_policy", ":=", "ordinary_input", ")", "return", "expression_result", "is", "(", "if", "state", ".", "position", "=", "0",
  "then", "invalid_expression", "elsif", "state", ".", "complete", "then", "(", "after", "=>", "state", ".", "position", ",", "minimum_length", "=>",
  "state", ".", "minimum_length", ",", "static_length", "=>", "state", ".", "static_length", ",", "dynamic_count", "=>", "state", ".", "dynamic_count", ",",
  "named_seen", "=>", "state", ".", "named_seen", ",", "empty_value", "=>", "state", ".", "empty_value", ",", "reads", "=>", "state", ".",
  "reads", ",", "first_index", "=>", "state", ".", "first_index", ",", "last_index", "=>", "state", ".", "last_index", ")", "else", "(",
  "declare", "next", ":", "constant", "expression_state", ":=", "expression_step", "(", "text", ",", "names", ",", "state", ",", "scalar_names", ",",
  "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",", "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", "=>",
  "exec_context", ",", "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")", ";", "begin", "(", "if", "next", ".",
  "position", "=", "0", "then", "invalid_expression", "elsif", "next", ".", "complete", "then", "(", "after", "=>", "next", ".", "position",
  ",", "minimum_length", "=>", "next", ".", "minimum_length", ",", "static_length", "=>", "next", ".", "static_length", ",", "dynamic_count", "=>", "next",
  ".", "dynamic_count", ",", "named_seen", "=>", "next", ".", "named_seen", ",", "empty_value", "=>", "next", ".", "empty_value", ",", "reads",
  "=>", "next", ".", "reads", ",", "first_index", "=>", "next", ".", "first_index", ",", "last_index", "=>", "next", ".", "last_index",
  ")", "else", "expression_tail", "(", "text", ",", "names", ",", "next", ",", "scalar_names", ",", "integer_hidden", ",", "arrays", ",",
  "initials", ",", "elaborating", ",", "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", "=>", "exec_context", ",", "catalog", "=>",
  "catalog", ",", "policy", "=>", "policy", ")", ")", ")", ")", ";"]

theorem tail_header : functionHeader "expression_tail" "is" tailFragment = some (formals ++ ["expression_result"]) := by
  simp only [formals, Normalization.worker_formals] <;> decide +kernel

theorem tail_body : Source.expressionBody "expression_tail" tailFragment = some tailBody := by
  decide +kernel

theorem tail_declaration : functionHeader "expression_tail" ";" tailFragment = some tailSpecification := by
  rw [Normalization.tail_declaration] <;> decide +kernel

def expressionFragment : List String := [
  "function", "expression_at", "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":", "binding_environment", ";", "scalar_names",
  ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays",
  ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings",
  ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor", ":=", "1", ";", "facts",
  ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context",
  ":=", "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=", "ordinary_input", ")", "return",
  "expression_result", "with", "global", "=>", "null", ",", "pre", "=>", "(", "runtime", "=>", "text", "'", "first", "=", "1",
  "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "context_first", "<=", "text", "'", "last",
  "+", "1", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_names", "(", "text",
  ",", "names", ")", "and", "then", "valid_read_inputs", "(", "text", ",", "exec_context", ",", "facts", ",", "catalog", ")", "and",
  "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".", "first", ",", "policy", ".", "mask", ".", "after",
  ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata",
  "(", "text", ",", "arrays", ")", ",", "static", "=>", "same_read_tables", "(", "exec_context", ",", "catalog", ",", "scalar_names", ",",
  "arrays", ",", "elaborating", ",", "declaration_count", ")", "and", "then", "(", "if", "catalog", ".", "role", "/=", "no_user_calls", "then",
  "names", "=", "exec_context", ".", "names", ")", ")", ",", "post", "=>", "(", "static", "=>", "(", "expression_at", "'",
  "result", ".", "after", "=", "0", "or", "else", "expression_at", "'", "result", ".", "after", "in", "position", "+", "1",
  "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "expression_at", "'", "result", "=", "expression_tail", "(",
  "text", ",", "names", ",", "(", "position", "=>", "position", ",", "minimum_length", "=>", "0", ",", "static_length", "=>", "0",
  ",", "dynamic_count", "=>", "0", ",", "operands", "=>", "0", ",", "depth", "=>", "0", ",", "named_seen", "=>", "false",
  ",", "need_operand", "=>", "true", ",", "complete", "=>", "false", ",", "empty_value", "=>", "false", ",", "reads", "=>", "scalar_expressions",
  ".", "no_reads", ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>", "scalars", ".",
  "singleton", "(", "0", ")", ")", ",", "scalar_names", ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",",
  "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", "=>", "exec_context", ",", "catalog", "=>", "catalog", ",", "policy", "=>",
  "policy", ")", ")", "and", "then", "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",", "expression_at", "'", "result",
  ".", "after", ",", "expression_at", "'", "result", ".", "reads", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>",
  "(", "text", "'", "last", "+", "1", ")", "-", "position", ",", "decreases", "=>", "27", ")", ";", "function",
  "expression_at", "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":", "binding_environment", ";", "scalar_names", ":",
  "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays", ":",
  "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".",
  "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor", ":=", "1", ";", "facts", ":",
  "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=",
  "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=", "ordinary_input", ")", "return", "expression_result",
  "is", "state", ":", "expression_state", ":=", "(", "position", "=>", "position", ",", "minimum_length", "=>", "0", ",", "static_length", "=>",
  "0", ",", "dynamic_count", "=>", "0", ",", "operands", "=>", "0", ",", "depth", "=>", "0", ",", "named_seen", "=>",
  "false", ",", "need_operand", "=>", "true", ",", "complete", "=>", "false", ",", "empty_value", "=>", "false", ",", "reads", "=>",
  "scalar_expressions", ".", "no_reads", ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>", "scalars",
  ".", "singleton", "(", "0", ")", ")", ";", "expected", ":", "constant", "expression_result", ":=", "expression_tail", "(", "text", ",",
  "names", ",", "state", ",", "scalar_names", ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",", "context_first", ",",
  "facts", ",", "declaration_count", ",", "exec_context", ",", "catalog", ",", "policy", ")", "with", "ghost", "=>", "static", ";", "begin",
  "while", "state", ".", "position", "/=", "0", "and", "then", "not", "state", ".", "complete", "loop", "pragma", "loop_invariant", "(",
  "valid_expression_state", "(", "text", ",", "state", ")", ")", ";", "pragma", "loop_invariant", "(", "state", ".", "position", ">=", "position",
  ")", ";", "pragma", "loop_invariant", "(", "if", "not", "state", ".", "need_operand", "then", "state", ".", "position", ">", "position",
  ")", ";", "pragma", "loop_invariant", "(", "if", "state", ".", "complete", "then", "not", "state", ".", "need_operand", ")", ";",
  "pragma", "loop_invariant", "(", "static", "=>", "expected", "=", "expression_tail", "(", "text", ",", "names", ",", "state", ",", "scalar_names",
  ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",", "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context",
  ",", "catalog", ",", "policy", ")", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "state", ".", "position", ")",
  ";", "declare", "tail", ":", "constant", "expression_result", ":=", "expression_tail", "(", "text", ",", "names", ",", "state", ",", "scalar_names",
  ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",", "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context",
  ",", "catalog", ",", "policy", ")", "with", "ghost", "=>", "static", ";", "next", ":", "constant", "expression_state", ":=", "expression_step",
  "(", "text", ",", "names", ",", "state", ",", "scalar_names", ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating",
  ",", "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", ",", "catalog", ",", "policy", ")", "with", "ghost", "=>",
  "static", ";", "begin", "pragma", "assert", "(", "static", "=>", "expected", "=", "tail", ")", ";", "pragma", "assert", "(",
  "static", "=>", "(", "if", "next", ".", "position", "=", "0", "then", "tail", "=", "invalid_expression", "elsif", "next", ".",
  "complete", "then", "tail", "=", "(", "after", "=>", "next", ".", "position", ",", "minimum_length", "=>", "next", ".", "minimum_length",
  ",", "static_length", "=>", "next", ".", "static_length", ",", "dynamic_count", "=>", "next", ".", "dynamic_count", ",", "named_seen", "=>", "next",
  ".", "named_seen", ",", "empty_value", "=>", "next", ".", "empty_value", ",", "reads", "=>", "next", ".", "reads", ",", "first_index",
  "=>", "next", ".", "first_index", ",", "last_index", "=>", "next", ".", "last_index", ")", "else", "tail", "=", "expression_tail", "(",
  "text", ",", "names", ",", "next", ",", "scalar_names", ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",",
  "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", ",", "catalog", ",", "policy", ")", ")", ")", ";", "state",
  ":=", "expression_step", "(", "text", ",", "names", ",", "state", ",", "scalar_names", ",", "integer_hidden", ",", "arrays", ",", "initials",
  ",", "elaborating", ",", "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", "=>", "exec_context", ",", "catalog", "=>", "catalog",
  ",", "policy", "=>", "policy", ")", ";", "end", ";", "end", "loop", ";", "if", "state", ".", "position", "=",
  "0", "then", "return", "invalid_expression", ";", "end", "if", ";", "return", "(", "after", "=>", "state", ".", "position", ",",
  "minimum_length", "=>", "state", ".", "minimum_length", ",", "static_length", "=>", "state", ".", "static_length", ",", "dynamic_count", "=>", "state", ".",
  "dynamic_count", ",", "named_seen", "=>", "state", ".", "named_seen", ",", "empty_value", "=>", "state", ".", "empty_value", ",", "reads", "=>",
  "state", ".", "reads", ",", "first_index", "=>", "state", ".", "first_index", ",", "last_index", "=>", "state", ".", "last_index", ")",
  ";", "end", "expression_at", ";"]

theorem expression_header : functionHeader "expression_at" "is" expressionFragment = some expressionHeader := by
  rw [Normalization.expression_header] <;> decide +kernel

theorem expression_declaration : functionHeader "expression_at" ";" expressionFragment = some expressionSpecification := by
  rw [Normalization.expression_declaration] <;> decide +kernel

def argumentFragment : List String := [
  "function", "argument_at", "(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>",
  "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1",
  "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text",
  ",", "argument_at", "'", "result", ")", ";", "function", "argument_at", "(", "text", ":", "string", ";", "state", ":", "parser_state",
  ")", "return", "parser_state", "is", "(", "declare", "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "state",
  ".", "position", ")", ";", "after", ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "first", ")", ";",
  "start", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "take_token", "(", "text",
  ",", "take_token", "(", "text", ",", "after", ",", "colon", ")", ",", "constant_keyword", ")", ",", "string_name", ")", ",",
  "assignment", ")", ";", "hidden", ":", "constant", "boolean", ":=", "first", "/=", "0", "and", "then", "after", ">", "first",
  "and", "then", "take_token", "(", "text", ",", "first", ",", "first_or_default_name", ")", "=", "after", ";", "prefix", ":", "constant",
  "literal_position", ":=", "names", ".", "association_after", "(", "text", ",", "take_token", "(", "text", ",", "names", ".", "operation_after", "(",
  "text", ",", "start", ",", "names", ".", "argument_call", ",", "hidden", ",", "state", ".", "context_first", ",", "state", ".",
  "package_first", ",", "state", ".", "package_after", ")", ",", "left_parenthesis", ")", ",", "true", ")", ";", "default_value", ":", "constant",
  "value_result", ":=", "literal_at", "(", "text", ",", "skip_at", "(", "text", ",", "prefix", ")", ")", ";", "following", ":",
  "constant", "literal_position", ":=", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "default_value", ".", "after", ",", "right_parenthesis",
  ")", ",", "semicolon", ")", ";", "begin", "(", "if", "not", "new_name_allowed", "(", "text", ",", "state", ",", "first",
  ",", "after", ",", "true", ")", "or", "else", "following", "=", "0", "or", "else", "state", ".", "names", ".",
  "count", "/=", "0", "then", "invalid_state", "else", "(", "add_binding", "(", "state", ",", "first", ",", "after", ",", "(",
  "after", "=>", "following", ",", "value_first", "=>", "0", ",", "minimum_length", "=>", "0", ",", "static_length", "=>", "0", ",",
  "dynamic_seen", "=>", "true", ",", "nonliteral_seen", "=>", "true", ",", "empty_value", "=>", "false", ",", "reference", "=>", "0", ",",
  "operands", "=>", "1", ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>", "(",
  "0", ",", "max_source_length", ")", ",", "reads", "=>", "scalar_expressions", ".", "no_reads", ")", ",", "false", ",", "following", ")",
  "with", "delta", "dynamic_first", "=>", "first", ",", "dynamic_after", "=>", "after", ",", "direct_uses", "=>", "(", "state", ".",
  "direct_uses", "with", "delta", "names", ".", "argument_call", "=>", "true", ")", ")", ")", ")", ";"]

theorem argument_checked_fragment : Initializers.ArgumentSource.Checked argumentFragment := by
  constructor <;> decide +kernel

def literalFragment : List String := [
  "function", "literal_at", "(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "value_result", "with", "global", "=>",
  "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1",
  "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static",
  "=>", "literal_at", "'", "result", ".", "value_first", "<=", "text", "'", "last", "+", "1", "and", "then", "(", "literal_at",
  "'", "result", ".", "after", "=", "0", "or", "else", "literal_at", "'", "result", ".", "after", "in", "position", "+",
  "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "not", "literal_at", "'", "result", ".", "dynamic_seen",
  "and", "then", "literal_at", "'", "result", ".", "reference", "=", "0", "and", "then", "(", "literal_at", "'", "result", "=",
  "(", "if", "position", "/=", "0", "and", "then", "position", "<=", "text", "'", "last", "and", "then", "text", "(",
  "position", ")", "=", "character", "'", "val", "(", "34", ")", "and", "then", "literal_end", "(", "text", ",", "position",
  "+", "1", ")", "/=", "0", "then", "(", "after", "=>", "literal_end", "(", "text", ",", "position", "+", "1",
  ")", ",", "value_first", "=>", "position", "+", "1", ",", "minimum_length", "=>", "literal_length", "(", "text", ",", "position", "+",
  "1", ")", ",", "static_length", "=>", "literal_length", "(", "text", ",", "position", "+", "1", ")", ",", "dynamic_seen", "=>",
  "false", ",", "nonliteral_seen", "=>", "false", ",", "empty_value", "=>", "false", ",", "reference", "=>", "0", ",", "operands", "=>",
  "1", ",", "reads", "=>", "scalar_expressions", ".", "no_reads", ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")",
  ",", "last_index", "=>", "scalars", ".", "singleton", "(", "scalars", ".", "value", "(", "literal_length", "(", "text", ",", "position",
  "+", "1", ")", ")", ")", ")", "else", "invalid_value", ")", ")", ")", ";", "function", "literal_at", "(", "text",
  ":", "string", ";", "position", ":", "literal_position", ")", "return", "value_result", "is", "next", ":", "cursor", ";", "length", ":",
  "capacity_value", ";", "matched", ":", "boolean", ";", "begin", "if", "position", "=", "0", "then", "return", "invalid_value", ";", "end",
  "if", ";", "next", ":=", "position", ";", "match_sized_literal", "(", "text", ",", "next", ",", "matched", ",", "length", ")",
  ";", "if", "not", "matched", "then", "return", "invalid_value", ";", "end", "if", ";", "return", "(", "after", "=>", "next",
  ",", "value_first", "=>", "position", "+", "1", ",", "minimum_length", "=>", "length", ",", "static_length", "=>", "length", ",", "dynamic_seen",
  "=>", "false", ",", "nonliteral_seen", "=>", "false", ",", "empty_value", "=>", "false", ",", "reference", "=>", "0", ",", "operands",
  "=>", "1", ",", "reads", "=>", "scalar_expressions", ".", "no_reads", ",", "first_index", "=>", "scalars", ".", "singleton", "(", "1",
  ")", ",", "last_index", "=>", "scalars", ".", "singleton", "(", "scalars", ".", "value", "(", "length", ")", ")", ")",
  ";", "end", "literal_at", ";"]

theorem literal_checked_fragment : LiteralSource.Checked literalFragment := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource
