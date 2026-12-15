module

public import Silver.ScalarCallConditionNativeCharacter
public import Silver.ScalarCallConditionNativeBooleanLeaf
public import Silver.ScalarCallConditionLowerLexing

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Normalization

/-! Complete normal forms reuse checked lexical leaves. Candidate lists are
verified against the unchanged model renderers by these proof terms. -/

def characterHeaderTokens : List String :=
  [
    "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
    "literal_position", ";", "facts", ":", "scalar_flow", ";", "initials", ":", "array_bindings",
    ".", "element_array", ":=", "array_bindings", ".", "empty_values", ";", "catalog", ":",
    "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=",
    "ordinary_input", ")", "return", "condition_result"]

theorem character_header : characterHeader = characterHeaderTokens := by
  simp only [characterHeaderTokens, characterHeader, leaf_6] <;> rfl

def characterSpecTokens : List String :=
  [
    "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
    "literal_position", ";", "facts", ":", "scalar_flow", ";", "initials", ":", "array_bindings",
    ".", "element_array", ":=", "array_bindings", ".", "empty_values", ";", "catalog", ":",
    "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=",
    "ordinary_input", ")", "return", "condition_result", "with", "global", "=>", "null", ",", "pre",
    "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..",
    "max_source_length", "and", "then", "valid_context", "(", "text", ",", "context", ")", "and",
    "then", "valid_function_catalog", "(", "text", ",", "catalog", ")", "and", "then",
    "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".", "first", ",", "policy", ".",
    "mask", ".", "after", ")", "and", "then", "valid_flow", "(", "context", ",", "facts", ")", "and",
    "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "runtime", "=>",
    "valid_condition", "(", "context", ",", "character_condition", "'", "result", ")", "and", "then",
    "(", "character_condition", "'", "result", ".", "after", "=", "0", "or", "else",
    "character_condition", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text",
    "'", "last", "+", "1", ")", ",", "static", "=>", "valid_result_reads", "(", "catalog", ",",
    "policy", ".", "watch", ",", "character_condition", "'", "result", ".", "after", ",",
    "character_condition", "'", "result", ".", "reads", ")", ")", ",", "subprogram_variant", "=>",
    "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-", "position", ",",
    "decreases", "=>", "24", ")"]

theorem character_spec : characterSpec = characterSpecTokens := by
  simp only [characterSpecTokens, characterSpec, characterHeader, leaf_6, leaf_7] <;> rfl

def characterBodyTokens : List String :=
  [
    "declare", "left", ":", "constant", "value_result", ":=", "character_at", "(", "text", ",",
    "position", ",", "context", ".", "names", ",", "context", ".", "scalar_names", ",", "context",
    ".", "array_names", ",", "initials", ",", "context", ".", "elaborating", ",", "facts", ",",
    "context", ".", "declaration_count", ",", "exec_context", "=>", "context", ",", "catalog", "=>",
    "catalog", ",", "policy", "=>", "policy", ")", ";", "operator", ":", "constant",
    "comparison_result", ":=", "scalar_comparison_at", "(", "text", ",", "left", ".", "after", ")",
    ";", "right", ":", "constant", "value_result", ":=", "(", "if", "operator", ".", "after", "=",
    "0", "then", "invalid_value", "else", "character_at", "(", "text", ",", "operator", ".", "after",
    ",", "context", ".", "names", ",", "context", ".", "scalar_names", ",", "context", ".",
    "array_names", ",", "initials", ",", "context", ".", "elaborating", ",", "facts", ",", "context",
    ".", "declaration_count", ",", "exec_context", "=>", "context", ",", "catalog", "=>", "catalog",
    ",", "policy", "=>", "policy", ")", ")", ";", "begin", "(", "if", "left", ".", "after", "=", "0",
    "or", "else", "operator", ".", "after", "=", "0", "or", "else", "right", ".", "after", "<=",
    "position", "or", "else", "not", "(", "left", ".", "nonliteral_seen", "or", "else", "right", ".",
    "nonliteral_seen", ")", "then", "(", "count", "=>", "facts", ".", "count", ",", "after", "=>",
    "0", ",", "reads", "=>", "scalar_expressions", ".", "no_reads", ",", "when_true", "=>", "(",
    "facts", "with", "delta", "path", "=>", "paths", ".", "empty_context", ")", ",", "when_false",
    "=>", "(", "facts", "with", "delta", "path", "=>", "paths", ".", "empty_context", ")", ")",
    "else", "(", "count", "=>", "facts", ".", "count", ",", "after", "=>", "right", ".", "after",
    ",", "reads", "=>", "scalar_expressions", ".", "union_reads", "(", "left", ".", "reads", ",",
    "right", ".", "reads", ")", ",", "when_true", "=>", "facts", ",", "when_false", "=>", "facts",
    ")", ")"]

theorem character_body : characterBody.render = characterBodyTokens := by
  simp only [characterBodyTokens, characterBody, CharacterBody.render, characterRead, ModelPosition.render, dottedReads, modelUnionBody, UnionArg.render, leaf_0, leaf_1, leaf_2, leaf_3, leaf_4, leaf_5, leaf_13, leaf_14, leaf_15] <;> rfl

def booleanLeafHeaderTokens : List String :=
  [
    "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
    "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog",
    ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array",
    ")", "return", "input_result"]

theorem boolean_leaf_header : booleanLeafHeader = booleanLeafHeaderTokens := by
  simp only [booleanLeafHeaderTokens, booleanLeafHeader, leaf_11] <;> rfl

def booleanLeafSpecTokens : List String :=
  [
    "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
    "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog",
    ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array",
    ")", "return", "input_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'",
    "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length",
    "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_context",
    "(", "text", ",", "context", ")", "and", "then", "valid_flow", "(", "context", ",", "facts", ")",
    "and", "then", "valid_function_catalog", "(", "text", ",", "catalog", ")", "and", "then",
    "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".", "first", ",", "policy", ".",
    "mask", ".", "after", ")", ",", "post", "=>", "(", "runtime", "=>", "(", "if",
    "read_boolean_leaf", "'", "result", ".", "after", "=", "0", "then", "read_boolean_leaf", "'",
    "result", "=", "invalid_input", "else", "read_boolean_leaf", "'", "result", ".", "after", "in",
    "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", ",", "static", "=>",
    "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",", "read_boolean_leaf", "'",
    "result", ".", "after", ",", "read_boolean_leaf", "'", "result", ".", "reads", ")", ")", ",",
    "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-",
    "position", ",", "decreases", "=>", "14", ")"]

theorem boolean_leaf_spec : booleanLeafSpec = booleanLeafSpecTokens := by
  simp only [booleanLeafSpecTokens, booleanLeafSpec, booleanLeafHeader, leaf_11, leaf_12] <;> rfl

def booleanLeafBodyTokens : List String :=
  [
    "name", ":", "constant", "scalar_expressions", ".", "name_reference", ":=", "scalar_expressions",
    ".", "read_reference", "(", "text", ",", "position", ")", ";", "head", ":", "constant",
    "packages", ".", "name_span", ":=", "(", "if", "name", ".", "qualifier_first", "=", "0", "then",
    "(", "name", ".", "first", ",", "name", ".", "after", ")", "else", "(", "name", ".",
    "qualifier_first", ",", "name", ".", "qualifier_after", ")", ")", ";", "flag", ":",
    "boolean_count", ";", "target", ":", "array_bindings", ".", "binding_count", ";", "begin", "if",
    "name", ".", "after", "=", "0", "or", "else", "packages", ".", "same_name", "(", "text", ",",
    "head", ",", "policy", ".", "mask", ")", "or", "else", "packages", ".", "same_name", "(", "text",
    ",", "head", ",", "(", "context", ".", "mask_first", ",", "context", ".", "mask_after", ")", ")",
    "then", "return", "invalid_input", ";", "end", "if", ";", "if", "boolean_atom_after", "(",
    "text", ",", "context", ",", "position", ")", "/=", "0", "then", "flag", ":=", "lookup_boolean",
    "(", "text", ",", "context", ".", "boolean_names", ",", "name", ".", "first", ",", "name", ".",
    "after", ",", "name", ".", "qualifier_first", ",", "name", ".", "qualifier_after", ")", ";",
    "if", "flag", "=", "0", "then", "return", "(", "name", ".", "after", ",", "scalar_expressions",
    ".", "no_reads", ")", ";", "end", "if", ";", "return", "(", "name", ".", "after", ",",
    "binding_read", "(", "catalog", ",", "policy", ".", "watch", ",", "(", "context", ".",
    "boolean_names", ".", "items", "(", "flag", ")", ".", "first", ",", "context", ".",
    "boolean_names", ".", "items", "(", "flag", ")", ".", "after", ")", ",", "functions", ".",
    "boolean_kind", ",", "name", ".", "qualifier_first", "/=", "0", ")", ")", ";", "elsif", "name",
    ".", "qualifier_first", "=", "0", "then", "target", ":=", "array_bindings", ".", "lookup", "(",
    "text", ",", "context", ".", "array_names", ",", "name", ".", "first", ",", "name", ".", "after",
    ")", ";", "if", "target", "/=", "0", "then", "return", "boolean_component", "(", "text", ",",
    "context", ",", "position", ",", "name", ",", "target", ",", "facts", ",", "catalog", ",",
    "policy", ",", "initials", ")", ";", "end", "if", ";", "end", "if", ";", "if", "catalog", ".",
    "role", "=", "no_user_calls", "then", "return", "invalid_input", ";", "end", "if", ";",
    "declare", "value", ":", "constant", "scalar_expressions", ".", "expression_result", ":=",
    "read_user_call", "(", "text", ",", "context", ",", "position", ",", "facts", ",", "catalog",
    ",", "functions", ".", "boolean_kind", ",", "policy", ",", "initials", ")", ";", "begin",
    "return", "(", "if", "value", ".", "after", "=", "0", "then", "invalid_input", "else", "(",
    "value", ".", "after", ",", "value", ".", "reads", ")", ")", ";", "end", ";", "end",
    "read_boolean_leaf", ";"]

theorem boolean_leaf_body : booleanLeaf.render = booleanLeafBodyTokens := by
  simp only [booleanLeafBodyTokens, booleanLeaf, BooleanLeafTree.render, leaf_8, leaf_9, leaf_10] <;> rfl

def primaryBodyTokens : List String :=
  [
    "if", "position", "=", "0", "then", "invalid_condition", "(", "facts", ")", "else", "(",
    "declare", "after", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",",
    "position", ",", "left_parenthesis", ")", ";", "atom", ":", "constant", "input_result", ":=",
    "(", "if", "after", "/=", "0", "then", "invalid_input", "else", "read_boolean_leaf", "(", "text",
    ",", "context", ",", "position", ",", "facts", ",", "catalog", ",", "policy", ",", "initials",
    ")", ")", ";", "begin", "(", "if", "after", "/=", "0", "then", "(", "declare", "result", ":",
    "constant", "condition_result", "(", "facts", ".", "count", ")", ":=", "condition_model", "(",
    "text", ",", "context", ",", "after", ",", "facts", ",", "initials", "=>", "initials", ",",
    "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")", ";", "close", ":", "constant",
    "literal_position", ":=", "take_token", "(", "text", ",", "result", ".", "after", ",",
    "right_parenthesis", ")", ";", "begin", "(", "if", "close", "=", "0", "then",
    "invalid_condition", "(", "facts", ")", "else", "(", "result", "with", "delta", "after", "=>",
    "close", ")", ")", ")", "elsif", "atom", ".", "after", "/=", "0", "then", "(", "facts", ".",
    "count", ",", "atom", ".", "after", ",", "facts", ",", "facts", ",", "atom", ".", "reads", ")",
    "elsif", "context", ".", "dynamic_first", "=", "0", "and", "then", "not", "context", ".",
    "procedure_effects", "then", "invalid_condition", "(", "facts", ")", "else", "(", "declare",
    "after_call", ":", "constant", "literal_position", ":=", "call_after", "(", "text", ",",
    "context", ",", "position", ",", "names", ".", "validity_call", ",", "policy", ".", "mask", ")",
    ";", "begin", "(", "if", "after_call", "=", "0", "then", "invalid_condition", "(", "facts", ")",
    "else", "(", "count", "=>", "facts", ".", "count", ",", "after", "=>", "after_call", ",",
    "reads", "=>", "scalar_expressions", ".", "validity_read", ",", "when_true", "=>", "(", "facts",
    "with", "delta", "path", "=>", "paths", ".", "assume_valid", "(", "facts", ".", "path", ")", ")",
    ",", "when_false", "=>", "(", "facts", "with", "delta", "path", "=>", "paths", ".",
    "assume_invalid", "(", "facts", ".", "path", ")", ")", ")", ")", ")", ")", ")"]

theorem primary_body : primaryBody.render = primaryBodyTokens := by
  simp only [primaryBodyTokens, primaryBody, PrimaryBody.render, modelRead, ModelPosition.render, PathAssumption.render, leaf_16, leaf_17, leaf_18, leaf_19, leaf_20, leaf_21, leaf_22, leaf_23, leaf_24] <;> rfl

def relationBodyTokens : List String :=
  [
    "if", "position", "=", "0", "then", "invalid_condition", "(", "facts", ")", "else", "(",
    "declare", "choice", ":", "constant", "relation_operand", ":=", "relation_operand_at", "(",
    "text", ",", "context", ",", "position", ",", "catalog", "=>", "catalog", ",", "policy", "=>",
    "policy", ")", ";", "left_length", ":", "constant", "length_result", ":=", "length_at", "(",
    "text", ",", "context", ",", "position", ",", "false", ")", ";", "left_scalar", ":", "constant",
    "scalar_expressions", ".", "expression_result", ":=", "(", "if", "choice", "/=",
    "integer_operand", "or", "else", "left_length", ".", "after", "/=", "0", "then",
    "scalar_expressions", ".", "invalid", "else", "read_scalar_in_flow", "(", "text", ",", "context",
    ",", "position", ",", "facts", ",", "initials", "=>", "initials", ",", "mask_first", "=>",
    "policy", ".", "mask", ".", "first", ",", "mask_after", "=>", "policy", ".", "mask", ".",
    "after", ",", "array_reads", "=>", "policy", ".", "array_reads", ",", "catalog", "=>", "catalog",
    ",", "watch", "=>", "policy", ".", "watch", ")", ")", ";", "begin", "(", "if", "choice", "=",
    "boolean_operand", "and", "then", "left_length", ".", "after", "=", "0", "then",
    "boolean_relation_model", "(", "text", ",", "context", ",", "position", ",", "facts", ",",
    "initials", ",", "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")", "elsif",
    "left_length", ".", "after", "/=", "0", "then", "(", "declare", "operator", ":", "constant",
    "comparison_result", ":=", "scalar_comparison_at", "(", "text", ",", "left_length", ".", "after",
    ")", ";", "right_length", ":", "constant", "length_result", ":=", "length_at", "(", "text", ",",
    "context", ",", "operator", ".", "after", ",", "true", ")", ";", "begin", "(", "if",
    "right_length", ".", "after", "<=", "position", "then", "invalid_condition", "(", "facts", ")",
    "else", "(", "count", "=>", "facts", ".", "count", ",", "after", "=>", "right_length", ".",
    "after", ",", "reads", "=>", "scalar_expressions", ".", "no_reads", ",", "when_true", "=>", "(",
    "facts", "with", "delta", "path", "=>", "paths", ".", "refine_bounds", "(", "facts", ".", "path",
    ",", "operator", ".", "operator", ",", "left_length", ".", "value", ",", "right_length", ".",
    "value", ",", "true", ")", ")", ",", "when_false", "=>", "(", "facts", "with", "delta", "path",
    "=>", "paths", ".", "refine_bounds", "(", "facts", ".", "path", ",", "operator", ".", "operator",
    ",", "left_length", ".", "value", ",", "right_length", ".", "value", ",", "false", ")", ")", ")",
    ")", ")", "elsif", "left_scalar", ".", "after", "/=", "0", "then", "(", "declare", "operator",
    ":", "constant", "comparison_result", ":=", "scalar_comparison_at", "(", "text", ",",
    "left_scalar", ".", "after", ")", ";", "right_scalar", ":", "constant", "scalar_expressions",
    ".", "expression_result", ":=", "(", "if", "operator", ".", "after", "=", "0", "then",
    "scalar_expressions", ".", "invalid", "else", "read_scalar_in_flow", "(", "text", ",", "context",
    ",", "operator", ".", "after", ",", "facts", ",", "initials", "=>", "initials", ",",
    "mask_first", "=>", "policy", ".", "mask", ".", "first", ",", "mask_after", "=>", "policy", ".",
    "mask", ".", "after", ",", "array_reads", "=>", "policy", ".", "array_reads", ",", "catalog",
    "=>", "catalog", ",", "watch", "=>", "policy", ".", "watch", ")", ")", ";", "begin", "(", "if",
    "right_scalar", ".", "after", "<=", "position", "then", "invalid_condition", "(", "facts", ")",
    "else", "scalar_condition", "(", "text", ",", "context", ",", "position", ",", "operator", ".",
    "after", ",", "facts", ",", "left_scalar", ",", "right_scalar", ",", "operator", ".", "operator",
    ")", ")", ")", "elsif", "choice", "=", "integer_operand", "or", "else", "context", ".", "pure",
    "then", "invalid_condition", "(", "facts", ")", "elsif", "choice", "=", "character_operand",
    "then", "character_condition", "(", "text", ",", "context", ",", "position", ",", "facts", ",",
    "initials", ",", "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")", "else", "(",
    "declare", "left", ":", "constant", "expression_result", ":=", "read_string_in_flow", "(",
    "text", ",", "context", ",", "position", ",", "facts", ",", "initials", "=>", "initials", ",",
    "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")", ";", "begin", "(", "if", "left",
    ".", "after", "/=", "0", "then", "(", "declare", "operator", ":", "constant",
    "comparison_result", ":=", "scalar_comparison_at", "(", "text", ",", "left", ".", "after", ")",
    ";", "begin", "(", "if", "operator", ".", "after", "=", "0", "or", "else", "operator", ".",
    "operator", "not", "in", "paths", ".", "equal", "|", "paths", ".", "unequal", "then",
    "invalid_condition", "(", "facts", ")", "else", "(", "declare", "right", ":", "constant",
    "expression_result", ":=", "read_string_in_flow", "(", "text", ",", "context", ",", "operator",
    ".", "after", ",", "facts", ",", "initials", "=>", "initials", ",", "catalog", "=>", "catalog",
    ",", "policy", "=>", "policy", ")", ";", "begin", "(", "if", "right", ".", "after", "<=",
    "position", "or", "else", "not", "(", "left", ".", "named_seen", "or", "else", "right", ".",
    "named_seen", ")", "or", "else", "not", "length_intervals", ".", "fits", "(", "facts", ".",
    "path", ",", "summary_of", "(", "left", ")", ")", "or", "else", "not", "length_intervals", ".",
    "fits", "(", "facts", ".", "path", ",", "summary_of", "(", "right", ")", ")", "then",
    "invalid_condition", "(", "facts", ")", "else", "(", "declare", "equal_facts", ":", "constant",
    "paths", ".", "context", ":=", "length_intervals", ".", "refine_equal", "(", "facts", ".",
    "path", ",", "summary_of", "(", "left", ")", ",", "summary_of", "(", "right", ")", ")", ";",
    "begin", "(", "count", "=>", "facts", ".", "count", ",", "after", "=>", "right", ".", "after",
    ",", "reads", "=>", "scalar_expressions", ".", "union_reads", "(", "left", ".", "reads", ",",
    "right", ".", "reads", ")", ",", "when_true", "=>", "(", "facts", "with", "delta", "path", "=>",
    "(", "if", "operator", ".", "operator", "=", "paths", ".", "equal", "then", "equal_facts",
    "else", "facts", ".", "path", ")", ")", ",", "when_false", "=>", "(", "facts", "with", "delta",
    "path", "=>", "(", "if", "operator", ".", "operator", "=", "paths", ".", "equal", "then",
    "facts", ".", "path", "else", "equal_facts", ")", ")", ")", ")", ")", ")", ")", ")", "else",
    "invalid_condition", "(", "facts", ")", ")", ")", ")", ")"]

theorem relation_body : relationBody.render = relationBodyTokens := by
  simp only [relationBodyTokens, relationBody, RelationBody.render, scalarReadTokens, modelRead, ModelPosition.render, lengthBody, LengthBody.render, lengthFlowTokens, stringBody, StringRelationBody.render, dottedReads, modelUnionBody, UnionArg.render, TextOutcome.render, TextPath.render, leaf_16, leaf_17, leaf_18, leaf_25, leaf_26, leaf_23, leaf_27, leaf_13, leaf_14, leaf_15, leaf_28, leaf_29, leaf_30, leaf_31, leaf_32, leaf_33, leaf_34, leaf_35, leaf_36, leaf_37, leaf_38, leaf_39] <;> rfl
end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Normalization
