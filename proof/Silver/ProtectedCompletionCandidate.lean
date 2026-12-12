module

public import Silver.ProtectedCompletionOutputTokens
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion.Native.Candidate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def tokens : List String := [
  "procedure", "package_completion_at", "(", "text", ":", "string", ";", "globals", ":", "in", "out", "parser_state", ";", "info",
  ":", "in", "out", "packages", ".", "metadata", ")", "with", "global", "=>", "null", ",", "pre", "=>",
  "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length",
  "and", "then", "valid_state", "(", "text", ",", "globals", ")", ",", "post", "=>", "valid_state", "(", "text",
  ",", "globals", ")", "and", "then", "(", "globals", ".", "position", "=", "0", "or", "else", "(",
  "globals", ".", "position", ">", "globals", ".", "position", "'", "old", "and", "then", "info", ".", "completed",
  ">", "info", ".", "completed", "'", "old", ")", ")", "is", "original", ":", "constant", "literal_position", ":=",
  "globals", ".", "position", ";", "header", ",", "frame", ":", "parser_state", ";", "item", ":", "packages", ".",
  "routine", ";", "object", ":", "package_object_result", ";", "reads", ":", "packages", ".", "state_set", ":=", "packages", ".",
  "empty_state_set", ";", "formal", ":", "packages", ".", "formal", ";", "mark", ":", "package_type_result", ";", "index", ":",
  "packages", ".", "routine_count_type", ";", "first", ",", "last", ",", "value_first", ",", "value_after", ",", "following", ",",
  "before", ":", "literal_position", ";", "initialized", ",", "prefix_acquires", ":", "boolean", ":=", "false", ";", "prefix_callees", ":",
  "packages", ".", "routine_set", ":=", "packages", ".", "empty_routine_set", ";", "begin", "if", "info", ".", "completed", ">=",
  "info", ".", "routine_count", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "index",
  ":=", "info", ".", "completed", "+", "1", ";", "package_signature_at", "(", "text", ",", "globals", ",", "info",
  ",", "true", ",", "header", ")", ";", "if", "header", ".", "position", "=", "0", "then", "globals",
  ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "item", ":=", "info", ".", "routines", "(",
  "index", ")", ";", "if", "item", ".", "count", ">", "0", "and", "then", "(", "item", ".",
  "formal_first", "=", "0", "or", "else", "item", ".", "formal_first", ">", "info", ".", "parameter_count", "or", "else",
  "item", ".", "count", ">", "info", ".", "parameter_count", "-", "item", ".", "formal_first", "+", "1", ")",
  "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "frame", ":=", "routine_frame", "(",
  "text", ",", "globals", ",", "info", ",", "index", ",", "header", ".", "position", ")", ";", "if",
  "frame", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "declare", "in_action", ":", "constant", "boolean", ":=", "index", "<=", "info", ".", "protected_routine_count", ";", "allows_effects",
  ":", "constant", "boolean", ":=", "item", ".", "kind", "=", "packages", ".", "procedure_routine", "and", "then", "not",
  "in_action", ";", "catalog", ":", "constant", "function_catalog", ":=", "package_catalog", "(", "frame", ",", "info", ",", "item",
  ",", "in_action", ")", ";", "begin", "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "and",
  "then", "take_token", "(", "text", ",", "frame", ".", "position", ",", "left_parenthesis", ")", "/=", "0", "then",
  "if", "in_action", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "declare", "context",
  ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "false", ",", "false", ")",
  ")", "with", "delta", "declaration_count", "=>", "0", ")", ";", "value", ":", "constant", "input_result", ":=", "expression_body",
  "(", "text", ",", "context", ",", "frame", ".", "position", ",", "(", "0", ",", "item", ".",
  "result_kind", ",", "item", ".", "result_bounds", ",", "0", ")", ",", "catalog", ")", ";", "begin", "if",
  "value", ".", "after", "<=", "original", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "following", ":=", "value", ".", "after", ";", "item", ".", "may_read", ":=", "value", ".", "reads",
  ".", "state_reads", ";", "item", ".", "direct_callees", ":=", "value", ".", "reads", ".", "direct_callees", ";", "item",
  ".", "may_write", ":=", "packages", ".", "empty_state_set", ";", "item", ".", "assigned", ":=", "false", ";", "end",
  ";", "else", "while", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")", "=",
  "0", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "frame", ")", "and", "then", "frame",
  ".", "position", ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "frame", ".", "position",
  ")", ";", "before", ":=", "frame", ".", "position", ";", "first", ":=", "skip_at", "(", "text", ",",
  "frame", ".", "position", ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";",
  "if", "item", ".", "count", ">", "0", "and", "then", "(", "for", "some", "i", "in", "item",
  ".", "formal_first", "..", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", "=>", "packages",
  ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "info", ".", "parameters",
  "(", "i", ")", ".", "body_name", ")", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "object", ":=", "package_object_at", "(", "text", ",", "frame", ",", "info", ",", "local",
  "=>", "true", ",", "catalog", "=>", "catalog", ")", ";", "if", "object", ".", "frame", ".", "position",
  "<=", "before", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "reads", ":=",
  "packages", ".", "union", "(", "reads", ",", "object", ".", "reads", ")", ";", "frame", ":=", "object",
  ".", "frame", ";", "end", "loop", ";", "frame", ".", "position", ":=", "take_token", "(", "text", ",",
  "frame", ".", "position", ",", "begin_keyword", ")", ";", "if", "item", ".", "count", ">", "0", "then",
  "for", "i", "in", "item", ".", "formal_first", "..", "item", ".", "formal_first", "+", "item", ".", "count",
  "-", "1", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "frame", ")", "and", "then",
  "frame", ".", "position", ">", "0", ")", ";", "formal", ":=", "info", ".", "parameters", "(", "i",
  ")", ";", "if", "formal", ".", "mode", "=", "procedures", ".", "output", "then", "if", "not", "packages",
  ".", "valid_name", "(", "text", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";",
  "return", ";", "end", "if", ";", "first", ":=", "skip_at", "(", "text", ",", "frame", ".", "position",
  ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";", "if", "not", "packages",
  ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "formal", ".", "body_name",
  ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "value_first", ":=", "take_token",
  "(", "text", ",", "last", ",", "assignment", ")", ";", "declare", "context", ":", "constant", "body_context", ":=",
  "(", "context_of", "(", "(", "frame", ",", "false", ",", "false", ")", ")", "with", "delta", "declaration_count",
  "=>", "0", ")", ";", "begin", "declare", "getter", ":", "constant", "scalar_expressions", ".", "expression_result", ":=", "read_user_call",
  "(", "text", ",", "context", ",", "value_first", ",", "initial_flow", "(", "context", ")", ",", "catalog", ",",
  "formal", ".", "kind", ",", "ordinary_input", ",", "array_bindings", ".", "empty_values", ",", "protected_getter", "=>", "true", ")",
  ";", "begin", "if", "getter", ".", "after", "/=", "0", "then", "if", "formal", ".", "kind", "=",
  "functions", ".", "integer_kind", "and", "then", "(", "scalars", ".", "is_empty", "(", "getter", ".", "bounds", ")",
  "or", "else", "not", "included", "(", "getter", ".", "bounds", ",", "formal", ".", "bounds", ")", ")",
  "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "value_after", ":=", "getter", ".",
  "after", ";", "prefix_acquires", ":=", "true", ";", "reads", ":=", "packages", ".", "union", "(", "reads", ",",
  "getter", ".", "reads", ".", "state_reads", ")", ";", "prefix_callees", ":=", "packages", ".", "union_callees", "(", "prefix_callees",
  ",", "getter", ".", "reads", ".", "direct_callees", ")", ";", "else", "declare", "value", ":", "constant", "input_result",
  ":=", "read_function_input", "(", "text", ",", "context", ",", "value_first", ",", "initial_flow", "(", "context", ")", ",",
  "catalog", ",", "(", "formal", ".", "body_name", ".", "first", ",", "formal", ".", "body_name", ".", "after",
  ",", "formal", ".", "kind", ",", "formal", ".", "bounds", ",", "0", ")", ",", "ordinary_input", ",",
  "array_bindings", ".", "empty_values", ")", ";", "begin", "value_after", ":=", "value", ".", "after", ";", "reads", ":=",
  "packages", ".", "union", "(", "reads", ",", "value", ".", "reads", ".", "state_reads", ")", ";", "prefix_callees",
  ":=", "packages", ".", "union_callees", "(", "prefix_callees", ",", "value", ".", "reads", ".", "direct_callees", ")", ";",
  "end", ";", "end", "if", ";", "end", ";", "end", ";", "following", ":=", "take_token", "(", "text",
  ",", "value_after", ",", "semicolon", ")", ";", "if", "following", "<=", "frame", ".", "position", "then", "globals",
  ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "frame", ".", "position", ":=", "following", ";",
  "initialized", ":=", "true", ";", "end", "if", ";", "end", "loop", ";", "for", "i", "in", "item",
  ".", "formal_first", "..", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", "loop", "formal",
  ":=", "info", ".", "parameters", "(", "i", ")", ";", "if", "formal", ".", "mode", "=", "procedures",
  ".", "output", "then", "if", "not", "packages", ".", "valid_name", "(", "text", ",", "formal", ".", "body_name",
  ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "mark", ":=", "(",
  "formal", ".", "body_type_name", ",", "formal", ".", "body_type_name", ".", "after", ",", "formal", ".", "kind", ",",
  "formal", ".", "bounds", ",", "formal", ".", "type_identity", ")", ";", "append_package_formal", "(", "frame", ",", "formal",
  ".", "body_name", ",", "mark", ",", "formal", ".", "mode", ")", ";", "if", "frame", ".", "position",
  "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "if",
  ";", "end", "loop", ";", "end", "if", ";", "if", "not", "valid_state", "(", "text", ",", "frame",
  ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "declare", "context", ":",
  "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "initialized", ",", "false", ")", ",",
  "procedure_effects", "=>", "allows_effects", ")", "with", "delta", "declaration_count", "=>", "0", ")", ";", "input", ":", "application_scan",
  ":=", "application_of", "(", "body_of", "(", "(", "frame", ",", "initialized", ",", "false", ")", ",", "procedure_effects",
  "=>", "allows_effects", ")", ")", ";", "input_count", ":", "constant", "scalar_expressions", ".", "binding_count", ":=", "input", ".",
  "count", ";", "result", ":", "application_scan", "(", "input_count", ")", ";", "begin", "input", ".", "allow_procedure_calls", ":=",
  "allows_effects", ";", "input", ".", "acquires_protected", ":=", "prefix_acquires", ";", "input", ".", "scan", ".", "reads", ".",
  "state_reads", ":=", "reads", ";", "input", ".", "scan", ".", "reads", ".", "direct_callees", ":=", "packages", ".",
  "union_callees", "(", "frame", ".", "direct_callees", ",", "prefix_callees", ")", ";", "result", ":=", "application_tail", "(", "text",
  ",", "context", ",", "input", ",", "(", "if", "item", ".", "kind", "=", "packages", ".", "function_routine",
  "then", "return_only", "else", "end_only", ")", ",", "item", ".", "kind", "=", "packages", ".", "procedure_routine", "and",
  "then", "not", "initialized", ",", "catalog", ",", "procedures", ".", "empty_metadata", ")", ";", "if", "result", ".",
  "scan", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "then", "declare", "value", ":", "constant",
  "input_result", ":=", "function_return", "(", "text", ",", "context", ",", "result", ".", "scan", ",", "(", "0",
  ",", "item", ".", "result_kind", ",", "item", ".", "result_bounds", ",", "0", ")", ",", "catalog", ")",
  ";", "begin", "value_after", ":=", "value", ".", "after", ";", "result", ".", "scan", ".", "reads", ":=",
  "scalar_expressions", ".", "union_reads", "(", "result", ".", "scan", ".", "reads", ",", "value", ".", "reads", ")",
  ";", "end", ";", "result", ".", "scan", ".", "position", ":=", "take_token", "(", "text", ",", "value_after",
  ",", "semicolon", ")", ";", "if", "result", ".", "scan", ".", "position", "=", "0", "or", "else",
  "result", ".", "scan", ".", "writes", "/=", "packages", ".", "empty_state_set", "then", "globals", ":=", "invalid_state", ";",
  "return", ";", "end", "if", ";", "end", "if", ";", "first", ":=", "skip_at", "(", "text", ",",
  "take_token", "(", "text", ",", "result", ".", "scan", ".", "position", ",", "end_keyword", ")", ")", ";",
  "last", ":=", "name_after", "(", "text", ",", "first", ")", ";", "following", ":=", "take_token", "(", "text",
  ",", "last", ",", "semicolon", ")", ";", "if", "following", "<=", "original", "or", "else", "not", "packages",
  ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "item", ".", "body_name",
  ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "if", "item", ".",
  "kind", "=", "packages", ".", "procedure_routine", "then", "item", ".", "effects", ":=", "(", "if", "in_action", "then", "procedures", ".", "no_effects", "else", "completed_effects", "(", "result", ".", "scan", ")", ")", ";", "info", ".", "direct_uses", ":=", "names", ".", "union", "(", "info", ".", "direct_uses",
  ",", "item", ".", "effects", ".", "direct_uses", ")", ";", "end", "if", ";", "item", ".", "may_read",
  ":=", "result", ".", "scan", ".", "reads", ".", "state_reads", ";", "item", ".", "direct_callees", ":=", "result",
  ".", "scan", ".", "reads", ".", "direct_callees", ";", "item", ".", "may_write", ":=", "result", ".", "scan",
  ".", "writes", ";", "item", ".", "assigned", ":=", "result", ".", "scan", ".", "assigned", ";", "item",
  ".", "acquires_protected", ":=", "result", ".", "acquires_protected", ";", "end", ";", "end", "if", ";", "item", ".",
  "body_after", ":=", "following", ";", "info", ".", "routines", "(", "index", ")", ":=", "item", ";", "info",
  ".", "completed", ":=", "index", ";", "info", ".", "assigned", ":=", "info", ".", "assigned", "or", "item",
  ".", "assigned", ";", "globals", ".", "position", ":=", "following", ";", "end", ";", "end", "package_completion_at", ";"
]

private theorem prefixTokens_eq : prefixTokens = [
  "original", ":", "constant", "literal_position", ":=", "globals", ".", "position", ";", "header", ",", "frame", ":", "parser_state",
  ";", "item", ":", "packages", ".", "routine", ";", "object", ":", "package_object_result", ";", "reads", ":", "packages",
  ".", "state_set", ":=", "packages", ".", "empty_state_set", ";", "formal", ":", "packages", ".", "formal", ";", "mark",
  ":", "package_type_result", ";", "index", ":", "packages", ".", "routine_count_type", ";", "first", ",", "last", ",", "value_first",
  ",", "value_after", ",", "following", ",", "before", ":", "literal_position", ";", "initialized", ",", "prefix_acquires", ":", "boolean",
  ":=", "false", ";", "prefix_callees", ":", "packages", ".", "routine_set", ":=", "packages", ".", "empty_routine_set", ";", "begin",
  "if", "info", ".", "completed", ">=", "info", ".", "routine_count", "then", "globals", ":=", "invalid_state", ";", "return",
  ";", "end", "if", ";", "index", ":=", "info", ".", "completed", "+", "1", ";", "package_signature_at", "(",
  "text", ",", "globals", ",", "info", ",", "true", ",", "header", ")", ";", "if", "header", ".",
  "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "item",
  ":=", "info", ".", "routines", "(", "index", ")", ";", "if", "item", ".", "count", ">", "0",
  "and", "then", "(", "item", ".", "formal_first", "=", "0", "or", "else", "item", ".", "formal_first", ">",
  "info", ".", "parameter_count", "or", "else", "item", ".", "count", ">", "info", ".", "parameter_count", "-", "item",
  ".", "formal_first", "+", "1", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "frame", ":=", "routine_frame", "(", "text", ",", "globals", ",", "info", ",", "index", ",", "header",
  ".", "position", ")", ";", "if", "frame", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state",
  ";", "return", ";", "end", "if", ";"
] := by decide +kernel

private theorem contextTokens_eq : contextTokens = [
  "declare", "in_action", ":", "constant", "boolean", ":=", "index", "<=", "info", ".", "protected_routine_count", ";", "allows_effects", ":",
  "constant", "boolean", ":=", "item", ".", "kind", "=", "packages", ".", "procedure_routine", "and", "then", "not", "in_action",
  ";", "catalog", ":", "constant", "function_catalog", ":=", "package_catalog", "(", "frame", ",", "info", ",", "item", ",",
  "in_action", ")", ";", "begin"
] := by decide +kernel

private theorem choiceTokens_eq : choiceTokens = [
  "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "and", "then", "take_token", "(", "text", ",",
  "frame", ".", "position", ",", "left_parenthesis", ")", "/=", "0", "then"
] := by decide +kernel

private theorem expressionTokens_eq : expressionTokens = [
  "if", "in_action", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "declare", "context",
  ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "false", ",", "false", ")",
  ")", "with", "delta", "declaration_count", "=>", "0", ")", ";", "value", ":", "constant", "input_result", ":=", "expression_body",
  "(", "text", ",", "context", ",", "frame", ".", "position", ",", "(", "0", ",", "item", ".",
  "result_kind", ",", "item", ".", "result_bounds", ",", "0", ")", ",", "catalog", ")", ";", "begin", "if",
  "value", ".", "after", "<=", "original", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "following", ":=", "value", ".", "after", ";", "item", ".", "may_read", ":=", "value", ".", "reads",
  ".", "state_reads", ";", "item", ".", "direct_callees", ":=", "value", ".", "reads", ".", "direct_callees", ";", "item",
  ".", "may_write", ":=", "packages", ".", "empty_state_set", ";", "item", ".", "assigned", ":=", "false", ";", "end",
  ";"
] := by decide +kernel

private theorem localTokens_eq : localTokens = [
  "while", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")", "=", "0", "loop",
  "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "frame", ")", "and", "then", "frame", ".", "position",
  ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "frame", ".", "position", ")", ";",
  "before", ":=", "frame", ".", "position", ";", "first", ":=", "skip_at", "(", "text", ",", "frame", ".",
  "position", ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";", "if", "item",
  ".", "count", ">", "0", "and", "then", "(", "for", "some", "i", "in", "item", ".", "formal_first",
  "..", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", "=>", "packages", ".", "same_name",
  "(", "text", ",", "(", "first", ",", "last", ")", ",", "info", ".", "parameters", "(", "i",
  ")", ".", "body_name", ")", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "object", ":=", "package_object_at", "(", "text", ",", "frame", ",", "info", ",", "local", "=>", "true",
  ",", "catalog", "=>", "catalog", ")", ";", "if", "object", ".", "frame", ".", "position", "<=", "before",
  "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "reads", ":=", "packages", ".",
  "union", "(", "reads", ",", "object", ".", "reads", ")", ";", "frame", ":=", "object", ".", "frame",
  ";", "end", "loop", ";"
] := by decide +kernel

private theorem beginTokens_eq : beginTokens = [
  "frame", ".", "position", ":=", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")",
  ";"
] := by decide +kernel


private theorem validTokens_eq : validTokens = [
  "if", "not", "valid_state", "(", "text", ",", "frame", ")", "then", "globals", ":=", "invalid_state", ";", "return",
  ";", "end", "if", ";"
] := by decide +kernel

private theorem statementTokens_eq : statementTokens = [
  "declare", "context", ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "initialized", ",",
  "false", ")", ",", "procedure_effects", "=>", "allows_effects", ")", "with", "delta", "declaration_count", "=>", "0", ")", ";",
  "input", ":", "application_scan", ":=", "application_of", "(", "body_of", "(", "(", "frame", ",", "initialized", ",", "false",
  ")", ",", "procedure_effects", "=>", "allows_effects", ")", ")", ";", "input_count", ":", "constant", "scalar_expressions", ".", "binding_count",
  ":=", "input", ".", "count", ";", "result", ":", "application_scan", "(", "input_count", ")", ";", "begin", "input",
  ".", "allow_procedure_calls", ":=", "allows_effects", ";", "input", ".", "acquires_protected", ":=", "prefix_acquires", ";", "input", ".", "scan",
  ".", "reads", ".", "state_reads", ":=", "reads", ";", "input", ".", "scan", ".", "reads", ".", "direct_callees",
  ":=", "packages", ".", "union_callees", "(", "frame", ".", "direct_callees", ",", "prefix_callees", ")", ";", "result", ":=",
  "application_tail", "(", "text", ",", "context", ",", "input", ",", "(", "if", "item", ".", "kind", "=",
  "packages", ".", "function_routine", "then", "return_only", "else", "end_only", ")", ",", "item", ".", "kind", "=", "packages",
  ".", "procedure_routine", "and", "then", "not", "initialized", ",", "catalog", ",", "procedures", ".", "empty_metadata", ")", ";",
  "if", "result", ".", "scan", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return",
  ";", "end", "if", ";", "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "then", "declare",
  "value", ":", "constant", "input_result", ":=", "function_return", "(", "text", ",", "context", ",", "result", ".", "scan",
  ",", "(", "0", ",", "item", ".", "result_kind", ",", "item", ".", "result_bounds", ",", "0", ")",
  ",", "catalog", ")", ";", "begin", "value_after", ":=", "value", ".", "after", ";", "result", ".", "scan",
  ".", "reads", ":=", "scalar_expressions", ".", "union_reads", "(", "result", ".", "scan", ".", "reads", ",", "value",
  ".", "reads", ")", ";", "end", ";", "result", ".", "scan", ".", "position", ":=", "take_token", "(",
  "text", ",", "value_after", ",", "semicolon", ")", ";", "if", "result", ".", "scan", ".", "position", "=",
  "0", "or", "else", "result", ".", "scan", ".", "writes", "/=", "packages", ".", "empty_state_set", "then", "globals",
  ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "if", ";", "first", ":=", "skip_at",
  "(", "text", ",", "take_token", "(", "text", ",", "result", ".", "scan", ".", "position", ",", "end_keyword",
  ")", ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";", "following", ":=",
  "take_token", "(", "text", ",", "last", ",", "semicolon", ")", ";", "if", "following", "<=", "original", "or",
  "else", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",",
  "item", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";",
  "if", "item", ".", "kind", "=", "packages", ".", "procedure_routine", "then", "item", ".", "effects", ":=", "(", "if", "in_action", "then", "procedures", ".", "no_effects", "else", "completed_effects", "(", "result", ".", "scan", ")", ")", ";", "info", ".", "direct_uses", ":=", "names", ".", "union", "(",
  "info", ".", "direct_uses", ",", "item", ".", "effects", ".", "direct_uses", ")", ";", "end", "if", ";",
  "item", ".", "may_read", ":=", "result", ".", "scan", ".", "reads", ".", "state_reads", ";", "item", ".",
  "direct_callees", ":=", "result", ".", "scan", ".", "reads", ".", "direct_callees", ";", "item", ".", "may_write", ":=",
  "result", ".", "scan", ".", "writes", ";", "item", ".", "assigned", ":=", "result", ".", "scan", ".",
  "assigned", ";", "item", ".", "acquires_protected", ":=", "result", ".", "acquires_protected", ";", "end", ";"
] := by decide +kernel

private theorem footerTokens_eq : footerTokens = [
  "item", ".", "body_after", ":=", "following", ";", "info", ".", "routines", "(", "index", ")", ":=", "item",
  ";", "info", ".", "completed", ":=", "index", ";", "info", ".", "assigned", ":=", "info", ".", "assigned",
  "or", "item", ".", "assigned", ";", "globals", ".", "position", ":=", "following", ";", "end", ";", "end",
  "package_completion_at", ";"
] := by decide +kernel

theorem checked : Checked tokens := by
  constructor
  · decide +kernel
  · simp only [bodyTokens, render, tree, prefixTokens_eq, contextTokens_eq, choiceTokens_eq, expressionTokens_eq, localTokens_eq, beginTokens_eq, outputTokens_eq, validTokens_eq, statementTokens_eq, footerTokens_eq]
    decide +kernel

end Silver.Packages.ProtectedObjects.Completion.Native.Candidate
