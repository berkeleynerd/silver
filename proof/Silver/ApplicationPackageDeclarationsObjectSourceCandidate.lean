module

public import Silver.ApplicationPackageDeclarationsObjectScalarSource
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageDeclarations.ObjectSourceChecks
open SourceBridge ScalarFunctions.Initializers

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Original Output_Profile excerpts for the public Integer reader, the two
intermediate record types and the complete object declaration reader. -/
def profileCandidate : List String := [
  "function", "read_integer_expression", "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":", "scalar_expressions", ".", "environment",
  ";", "mask_first", ":", "literal_position", ":=", "0", ";", "mask_after", ":", "literal_position", ":=", "0", ";", "allow_sign", ":", "boolean",
  ":=", "true", ";", "arrays", ":", "silver_array_bindings", ".", "metadata", ":=", "silver_array_bindings", ".", "empty_metadata", ";", "initials", ":", "silver_array_bindings",
  ".", "element_array", ":=", "silver_array_bindings", ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "array_reads", ":", "scalar_expressions",
  ".", "array_read_mode", ":=", "scalar_expressions", ".", "all_elements", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions",
  ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=", "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions",
  ";", "watch", ":", "watched_object", ":=", "no_watched_object", ")", "return", "scalar_expressions", ".", "expression_result", "with", "global", "=>", "null", ",",
  "pre", "=>", "(", "runtime", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in",
  "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_read_inputs", "(",
  "text", ",", "exec_context", ",", "facts", ",", "catalog", ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",",
  "names", ")", "and", "then", "valid_name_state", "(", "text", ",", "mask_first", ",", "mask_after", ")", "and", "then", "silver_array_bindings", ".",
  "valid_metadata", "(", "text", ",", "arrays", ")", ",", "static", "=>", "same_read_tables", "(", "exec_context", ",", "catalog", ",", "names",
  ",", "arrays", ",", "elaborating", ",", "declaration_count", ")", ")", ",", "post", "=>", "(", "runtime", "=>", "read_integer_expression", "'",
  "result", ".", "after", "=", "0", "or", "else", "(", "read_integer_expression", "'", "result", ".", "after", "in", "position", "+",
  "1", "..", "text", "'", "last", "+", "1", "and", "then", "read_integer_expression", "'", "result", ".", "operands", ">", "0",
  ")", ",", "static", "=>", "valid_result_reads", "(", "catalog", ",", "watch", ",", "read_integer_expression", "'", "result", ".", "after", ",",
  "read_integer_expression", "'", "result", ".", "reads", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'",
  "last", "+", "1", ")", "-", "position", ",", "decreases", "=>", "20", ")", ";",
  "function", "read_integer_expression", "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":", "scalar_expressions", ".", "environment",
  ";", "mask_first", ":", "literal_position", ":=", "0", ";", "mask_after", ":", "literal_position", ":=", "0", ";", "allow_sign", ":", "boolean",
  ":=", "true", ";", "arrays", ":", "silver_array_bindings", ".", "metadata", ":=", "silver_array_bindings", ".", "empty_metadata", ";", "initials", ":", "silver_array_bindings",
  ".", "element_array", ":=", "silver_array_bindings", ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "array_reads", ":", "scalar_expressions",
  ".", "array_read_mode", ":=", "scalar_expressions", ".", "all_elements", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":", "scalar_expressions",
  ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=", "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions",
  ";", "watch", ":", "watched_object", ":=", "no_watched_object", ")", "return", "scalar_expressions", ".", "expression_result", "is", "(", "declare", "head", ":",
  "constant", "scalar_expressions", ".", "expression_result", ":=", "read_signed_term", "(", "text", ",", "position", ",", "names", ",", "mask_first", ",", "mask_after",
  ",", "allow_sign", ",", "arrays", ",", "initials", ",", "elaborating", ",", "array_reads", ",", "facts", ",", "declaration_count", ",", "exec_context",
  "=>", "exec_context", ",", "catalog", "=>", "catalog", ",", "watch", "=>", "watch", ")", ";", "begin", "(", "if", "head",
  ".", "after", "=", "0", "then", "scalar_expressions", ".", "invalid", "else", "read_tail", "(", "text", ",", "head", ",", "adding",
  ",", "names", ",", "mask_first", ",", "mask_after", ",", "arrays", ",", "initials", ",", "elaborating", ",", "array_reads", ",", "facts",
  ",", "declaration_count", ",", "exec_context", "=>", "exec_context", ",", "catalog", "=>", "catalog", ",", "watch", "=>", "watch", ")", ")",
  ")", ";", "type", "scalar_constraint_result", "is", "record", "after", ":", "literal_position", ";", "bounds", ":", "scalars", ".", "interval", ";",
  "end", "record", ";", "type", "static_boolean_result", "is", "record", "after", ":", "literal_position", ":=", "0", ";", "value", ":", "boolean",
  ":=", "false", ";", "end", "record", ";", "type", "package_object_result", "is", "record", "frame", ":", "parser_state", ":=", "invalid_state", ";",
  "name", ":", "packages", ".", "name_span", ":=", "packages", ".", "no_name", ";", "mark", ":", "package_type_result", ":=", "invalid_package_type", ";",
  "init_first", ",", "init_after", ":", "literal_position", ":=", "0", ";", "initial_bounds", ":", "scalars", ".", "interval", ":=", "scalars", ".",
  "empty", ";", "reads", ":", "packages", ".", "state_set", ":=", "packages", ".", "empty_state_set", ";", "constant_object", ",", "boolean_value", ":",
  "boolean", ":=", "false", ";", "end", "record", ";", "invalid_package_object", ":", "constant", "package_object_result", ":=", "(", "others", "=>", "<",
  ">", ")", ";", "function", "package_object_at", "(", "text", ":", "string", ";", "frame", ":", "parser_state", ";", "info", ":",
  "packages", ".", "metadata", ";", "local", ":", "boolean", ":=", "false", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "protected_component", ":", "boolean", ":=", "false", ")",
  "return", "package_object_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then",
  "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "frame", ")", "and",
  "then", "valid_function_catalog", "(", "text", ",", "catalog", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "package_object_at", "'",
  "result", ".", "frame", ")", "and", "then", "packages", ".", "within", "(", "package_object_at", "'", "result", ".", "reads", ",",
  "catalog", ".", "library_info", ".", "state_count", ")", "and", "then", "(", "if", "not", "local", "or", "else", "package_object_at", "'",
  "result", ".", "frame", ".", "position", "=", "0", "then", "package_object_at", "'", "result", ".", "reads", "=", "packages", ".",
  "empty_state_set", ")", "and", "then", "package_object_at", "'", "result", ".", "init_first", "<=", "text", "'", "last", "+", "1", "and",
  "then", "package_object_at", "'", "result", ".", "init_after", "<=", "text", "'", "last", "+", "1", "and", "then", "(", "package_object_at",
  "'", "result", ".", "frame", ".", "position", "=", "0", "or", "else", "package_object_at", "'", "result", ".", "frame", ".",
  "position", ">", "frame", ".", "position", ")", "is", "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",",
  "frame", ".", "position", ")", ";", "last", ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "first", ")",
  ";", "colon_end", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",", "last", ",", "colon", ")", ";", "constant_end",
  ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",", "colon_end", ",", "constant_keyword", ")", ";", "result", ":", "package_object_result",
  ";", "constraint", ":", "scalar_constraint_result", ";", "value", ":", "scalar_expressions", ".", "expression_result", ";", "flag", ":", "static_boolean_result", ";", "after",
  ":", "literal_position", ";", "begin", "if", "not", "packages", ".", "valid_name", "(", "text", ",", "(", "first", ",", "last",
  ")", ")", "or", "else", "colon_end", "=", "0", "then", "return", "invalid_package_object", ";", "end", "if", ";", "result", ".",
  "name", ":=", "(", "first", ",", "last", ")", ";", "if", "local", "or", "else", "protected_component", "then", "if", "protected_component", "and", "then", "not", "package_name_fresh", "(", "text", ",", "info", ",", "result", ".", "name",
  ",", "true", ")", "then", "return", "invalid_package_object", ";", "end", "if", ";", "result", ".", "frame", ":=", "hide_outer",
  "(", "text", ",", "frame", ",", "info", ",", "result", ".", "name", ")", ";", "elsif", "package_name_fresh", "(", "text",
  ",", "info", ",", "result", ".", "name", ")", "and", "then", "new_name_allowed", "(", "text", ",", "frame", ",", "first",
  ",", "last", ",", "false", ")", "then", "result", ".", "frame", ":=", "(", "frame", "with", "delta", "hiding", "=>",
  "hide_name", "(", "text", ",", "frame", ".", "hiding", ",", "first", ",", "last", ")", ")", ";", "else", "return",
  "invalid_package_object", ";", "end", "if", ";", "if", "result", ".", "frame", ".", "position", "=", "0", "then", "return", "invalid_package_object",
  ";", "end", "if", ";", "result", ".", "constant_object", ":=", "constant_end", "/=", "0", ";", "result", ".", "mark", ":=",
  "package_type_at", "(", "text", ",", "result", ".", "frame", ",", "info", ",", "(", "if", "constant_end", "=", "0", "then",
  "colon_end", "else", "constant_end", ")", ")", ";", "if", "result", ".", "mark", ".", "after", "=", "0", "then", "return",
  "invalid_package_object", ";", "end", "if", ";", "constraint", ":=", "(", "result", ".", "mark", ".", "after", ",", "result", ".",
  "mark", ".", "bounds", ")", ";", "if", "result", ".", "mark", ".", "kind", "=", "functions", ".", "integer_kind", "then",
  "constraint", ":=", "scalar_constraint_at", "(", "text", ",", "result", ".", "mark", ".", "after", ",", "result", ".", "frame", ".",
  "scalar_names", ",", "result", ".", "mark", ".", "bounds", ")", ";", "end", "if", ";", "result", ".", "mark", ".",
  "bounds", ":=", "constraint", ".", "bounds", ";", "result", ".", "init_first", ":=", "skip_at", "(", "text", ",", "take_token", "(",
  "text", ",", "constraint", ".", "after", ",", "assignment", ")", ")", ";", "if", "result", ".", "init_first", "=", "0",
  "then", "return", "invalid_package_object", ";", "end", "if", ";", "if", "result", ".", "mark", ".", "kind", "=", "functions", ".",
  "integer_kind", "then", "value", ":=", "(", "if", "local", "then", "integer_initializer", "(", "text", ",", "result", ".", "frame", ",",
  "result", ".", "init_first", ",", "first", ",", "last", ",", "(", "catalog", "with", "delta", "type_names", "=>", "result", ".",
  "frame", ".", "subtype_names", ")", ")", "else", "read_integer_expression", "(", "text", ",", "result", ".", "init_first", ",", "result", ".",
  "frame", ".", "scalar_names", ",", "first", ",", "last", ",", "elaborating", "=>", "true", ")", ")", ";", "if", "value",
  ".", "after", "=", "0", "or", "else", "scalars", ".", "is_empty", "(", "value", ".", "bounds", ")", "or", "else",
  "not", "included", "(", "value", ".", "bounds", ",", "constraint", ".", "bounds", ")", "or", "else", "(", "not", "local",
  "and", "then", "value", ".", "bounds", ".", "lower", "/=", "value", ".", "bounds", ".", "upper", ")", "or", "else",
  "result", ".", "frame", ".", "scalar_names", ".", "count", "=", "scalar_expressions", ".", "max_bindings", "then", "return", "invalid_package_object", ";", "end",
  "if", ";", "result", ".", "init_after", ":=", "value", ".", "after", ";", "result", ".", "reads", ":=", "value", ".",
  "reads", ".", "state_reads", ";", "result", ".", "frame", ".", "direct_callees", ":=", "packages", ".", "union_callees", "(", "frame", ".", "direct_callees", ",", "value", ".",
  "reads", ".", "direct_callees", ")", ";", "result", ".", "initial_bounds", ":=", "value", ".", "bounds", ";", "result", ".", "frame", ".",
  "scalar_names", ":=", "scalar_expressions", ".", "append", "(", "result", ".", "frame", ".", "scalar_names", ",", "(", "first", ",", "last",
  ",", "value", ".", "bounds", ",", "constant_end", "/=", "0", "and", "then", "value", ".", "static", ",", "constraint", ".",
  "bounds", ",", "constant_end", "=", "0", ",", "0", ",", "0", ")", ")", ";", "else", "if", "local", "then",
  "declare", "context", ":", "constant", "body_context", ":=", "initialization_context", "(", "result", ".", "frame", ",", "first", ",", "last", ")",
  ";", "value", ":", "condition_result", "(", "context", ".", "scalar_names", ".", "count", ")", ";", "begin", "read_condition_into", "(", "text",
  ",", "context", ",", "result", ".", "init_first", ",", "initial_flow", "(", "context", ")", ",", "value", ",", "result", ".",
  "frame", ".", "array_names", ".", "values", ",", "(", "catalog", "with", "delta", "type_names", "=>", "result", ".", "frame", ".",
  "subtype_names", ")", ")", ";", "after", ":=", "value", ".", "after", ";", "result", ".", "reads", ":=", "value", ".",
  "reads", ".", "state_reads", ";", "result", ".", "frame", ".", "direct_callees", ":=", "packages", ".", "union_callees", "(", "frame", ".", "direct_callees",
  ",", "value", ".", "reads", ".", "direct_callees", ")", ";", "end", ";", "else", "after", ":=", "boolean_initializer", "(", "text", ",", "result", ".", "frame",
  ",", "result", ".", "init_first", ",", "first", ",", "last", ",", "no_functions", ")", ".", "after", ";", "end", "if", ";", "if",
  "after", "=", "0", "or", "else", "result", ".", "frame", ".", "boolean_names", ".", "count", "=", "max_boolean_bindings", "then", "return",
  "invalid_package_object", ";", "end", "if", ";", "if", "not", "local", "then", "flag", ":=", "static_boolean_at", "(", "text", ",", "result",
  ".", "frame", ",", "result", ".", "init_first", ")", ";", "if", "flag", ".", "after", "/=", "after", "then", "return",
  "invalid_package_object", ";", "end", "if", ";", "result", ".", "boolean_value", ":=", "flag", ".", "value", ";", "end", "if", ";",
  "result", ".", "init_after", ":=", "after", ";", "result", ".", "initial_bounds", ":=", "scalars", ".", "singleton", "(", "if", "result",
  ".", "boolean_value", "then", "1", "else", "0", ")", ";", "result", ".", "frame", ".", "boolean_names", ".", "count", ":=",
  "result", ".", "frame", ".", "boolean_names", ".", "count", "+", "1", ";", "result", ".", "frame", ".", "boolean_names", ".",
  "items", "(", "result", ".", "frame", ".", "boolean_names", ".", "count", ")", ":=", "(", "first", ",", "last", ",",
  "constant_end", "=", "0", ",", "0", ",", "0", ",", "not", "local", ",", "result", ".", "boolean_value", ")", ";",
  "end", "if", ";", "result", ".", "frame", ".", "position", ":=", "take_token", "(", "text", ",", "result", ".", "init_after",
  ",", "semicolon", ")", ";", "if", "result", ".", "frame", ".", "position", "<=", "frame", ".", "position", "then", "return",
  "invalid_package_object", ";", "end", "if", ";", "return", "result", ";", "end", "package_object_at", ";"
]

theorem candidate_checked : Checked profileCandidate scalarCandidate where
  object := {
    header := by decide +kernel
    body := by
      simp only [PackageObjectNative.bodyTokens, PackageObjectNative.implementation, PackageObjectNative.Tree.render]
      decide +kernel
    record := by decide +kernel
    invalid := by decide +kernel }
  stages calls text frame info localObject catalog protectedComponent :=
    PackageObjectNative.run_eq calls text frame info localObject catalog protectedComponent
  constraintType := by decide +kernel
  staticType := by decide +kernel
  scalarType := scalar_record_source
  scalarDeclaration := by decide +kernel
  scalarSpecialization := by decide +kernel

end Silver.ApplicationPackageDeclarations.ObjectSourceChecks
