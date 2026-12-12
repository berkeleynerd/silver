module

public import Silver.ScalarInitializerArrayPostNormalization

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Initializers.NativeArrayModels.SourceNormalization

/-! Complete contract normal forms compose the explicit dynamic-post bridges
before reducing only their checked static lexical leaves and list concatenation. -/

def integerModelTokens : List String :=
  [
    "(", "text", ":", "string", ";", "source_state", ",", "result_state", ":", "parser_state", ";",
    "position", ":", "literal_position", ";", "length", ",", "parsed", ":", "array_bindings", ".",
    "element_count", ";", "component_bounds", ":", "scalars", ".", "interval", ";", "mask_first",
    ",", "mask_after", ":", "literal_position", ";", "catalog", ":", "function_catalog", ")",
    "return", "parser_state", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",",
    "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1",
    "..", "max_source_length", "and", "then", "valid_function_catalog", "(", "text", ",", "catalog",
    ")", "and", "then", "mask_after", "<=", "text", "'", "last", "+", "1", "and", "then",
    "valid_state", "(", "text", ",", "source_state", ")", "and", "then", "valid_state", "(", "text",
    ",", "result_state", ")", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and",
    "then", "parsed", "<=", "length", "and", "then", "length", "<=", "array_bindings", ".",
    "max_elements", "-", "source_state", ".", "array_names", ".", "used", "and", "then",
    "result_state", ".", "array_names", ".", "used", "=", "source_state", ".", "array_names", ".",
    "used", "+", "parsed", ",", "post", "=>", "valid_state", "(", "text", ",", "array_values_model",
    "'", "result", ")", "and", "then", "(", "if", "array_values_model", "'", "result", ".",
    "position", "/=", "0", "then", "array_values_model", "'", "result", ".", "position", ">=",
    "position", "and", "then", "array_values_model", "'", "result", "=", "(", "result_state", "with",
    "delta", "position", "=>", "array_values_model", "'", "result", ".", "position", ",",
    "direct_callees", "=>", "array_values_model", "'", "result", ".", "direct_callees", ",",
    "direct_uses", "=>", "names", ".", "with_validity_query", "(", "result_state", ".",
    "direct_uses", ",", "array_values_model", "'", "result", ".", "direct_uses", "(", "names", ".",
    "validity_call", ")", ")", ",", "array_names", "=>", "(", "result_state", ".", "array_names",
    "with", "delta", "used", "=>", "source_state", ".", "array_names", ".", "used", "+", "length",
    ",", "values", "=>", "array_values_model", "'", "result", ".", "array_names", ".", "values", ")",
    ")", "and", "then", "(", "for", "all", "slot", "in", "1", "..", "result_state", ".",
    "array_names", ".", "used", "=>", "array_values_model", "'", "result", ".", "array_names", ".",
    "values", "(", "slot", ")", "=", "result_state", ".", "array_names", ".", "values", "(", "slot",
    ")", ")", "and", "then", "(", "for", "all", "slot", "in", "result_state", ".", "array_names",
    ".", "used", "+", "1", "..", "source_state", ".", "array_names", ".", "used", "+", "length",
    "=>", "not", "scalars", ".", "is_empty", "(", "array_values_model", "'", "result", ".",
    "array_names", ".", "values", "(", "slot", ")", ")", "and", "then", "array_values_model", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", ".", "lower", ">=",
    "component_bounds", ".", "lower", "and", "then", "array_values_model", "'", "result", ".",
    "array_names", ".", "values", "(", "slot", ")", ".", "upper", "<=", "component_bounds", ".",
    "upper", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "length", "-",
    "parsed", ")"]

theorem integer_model : Kind.integer.modelContract = integerModelTokens := by
  rw [Kind.modelContract, integer_model_post]
  simp only [integerModelTokens, integerModelPostTokens, Kind.signature, Kind.boundsFormal, Kind.contractInputs, leaf_9, leaf_0, leaf_10, leaf_24, leaf_25, leaf_26, leaf_27, leaf_29, leaf_30, leaf_31, leaf_32, leaf_33] <;> rfl

def integerExecutableTokens : List String :=
  [
    "(", "text", ":", "string", ";", "source_state", ",", "result_state", ":", "parser_state", ";",
    "position", ":", "literal_position", ";", "length", ",", "parsed", ":", "array_bindings", ".",
    "element_count", ";", "component_bounds", ":", "scalars", ".", "interval", ";", "mask_first",
    ",", "mask_after", ":", "literal_position", ";", "catalog", ":", "function_catalog", ")",
    "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first",
    "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and",
    "then", "valid_function_catalog", "(", "text", ",", "catalog", ")", "and", "then", "mask_after",
    "<=", "text", "'", "last", "+", "1", "and", "then", "valid_state", "(", "text", ",",
    "source_state", ")", "and", "then", "valid_state", "(", "text", ",", "result_state", ")", "and",
    "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "parsed", "<=", "length",
    "and", "then", "length", "<=", "array_bindings", ".", "max_elements", "-", "source_state", ".",
    "array_names", ".", "used", "and", "then", "result_state", ".", "array_names", ".", "used", "=",
    "source_state", ".", "array_names", ".", "used", "+", "parsed", ",", "post", "=>", "(",
    "runtime", "=>", "valid_state", "(", "text", ",", "array_values_at", "'", "result", ")", "and",
    "then", "(", "if", "array_values_at", "'", "result", ".", "position", "/=", "0", "then",
    "array_values_at", "'", "result", ".", "position", ">=", "position", "and", "then",
    "array_values_at", "'", "result", "=", "(", "result_state", "with", "delta", "position", "=>",
    "array_values_at", "'", "result", ".", "position", ",", "direct_callees", "=>",
    "array_values_at", "'", "result", ".", "direct_callees", ",", "direct_uses", "=>", "names", ".",
    "with_validity_query", "(", "result_state", ".", "direct_uses", ",", "array_values_at", "'",
    "result", ".", "direct_uses", "(", "names", ".", "validity_call", ")", ")", ",", "array_names",
    "=>", "(", "result_state", ".", "array_names", "with", "delta", "used", "=>", "source_state",
    ".", "array_names", ".", "used", "+", "length", ",", "values", "=>", "array_values_at", "'",
    "result", ".", "array_names", ".", "values", ")", ")", "and", "then", "(", "for", "all", "slot",
    "in", "1", "..", "result_state", ".", "array_names", ".", "used", "=>", "array_values_at", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", "=", "result_state", ".",
    "array_names", ".", "values", "(", "slot", ")", ")", "and", "then", "(", "for", "all", "slot",
    "in", "result_state", ".", "array_names", ".", "used", "+", "1", "..", "source_state", ".",
    "array_names", ".", "used", "+", "length", "=>", "not", "scalars", ".", "is_empty", "(",
    "array_values_at", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")", ")",
    "and", "then", "array_values_at", "'", "result", ".", "array_names", ".", "values", "(", "slot",
    ")", ".", "lower", ">=", "component_bounds", ".", "lower", "and", "then", "array_values_at", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", ".", "upper", "<=",
    "component_bounds", ".", "upper", ")", ")", ",", "static", "=>", "array_values_at", "'",
    "result", "=", "array_values_model", "(", "text", ",", "source_state", ",", "result_state", ",",
    "position", ",", "length", ",", "parsed", ",", "component_bounds", ",", "mask_first", ",",
    "mask_after", ",", "catalog", ")", "and", "then", "same_parser_state", "(", "array_values_at",
    "'", "result", ",", "array_values_model", "(", "text", ",", "source_state", ",", "result_state",
    ",", "position", ",", "length", ",", "parsed", ",", "component_bounds", ",", "mask_first", ",",
    "mask_after", ",", "catalog", ")", ")", ")"]

theorem integer_executable : Kind.integer.executableContract = integerExecutableTokens := by
  rw [Kind.executableContract, integer_executable_post]
  simp only [integerExecutableTokens, integerExecutablePostTokens, Kind.signature, Kind.boundsFormal, Kind.boundsActual, Kind.contractInputs, Kind.model, Kind.executable, leaf_9, leaf_0, leaf_10, leaf_1, leaf_24, leaf_25, leaf_26, leaf_27, leaf_29, leaf_30, leaf_34, leaf_35, leaf_36, leaf_37, leaf_38, leaf_39, leaf_40] <;> rfl

def booleanModelTokens : List String :=
  [
    "(", "text", ":", "string", ";", "source_state", ",", "result_state", ":", "parser_state", ";",
    "position", ":", "literal_position", ";", "length", ",", "parsed", ":", "array_bindings", ".",
    "element_count", ";", "mask_first", ",", "mask_after", ":", "literal_position", ";", "catalog",
    ":", "function_catalog", ")", "return", "parser_state", "with", "ghost", "=>", "static", ",",
    "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text",
    "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_function_catalog",
    "(", "text", ",", "catalog", ")", "and", "then", "valid_state", "(", "text", ",", "source_state",
    ")", "and", "then", "valid_state", "(", "text", ",", "result_state", ")", "and", "then",
    "position", "<=", "text", "'", "last", "+", "1", "and", "then", "parsed", "<=", "length", "and",
    "then", "valid_name_state", "(", "text", ",", "mask_first", ",", "mask_after", ")", "and",
    "then", "length", "<=", "array_bindings", ".", "max_elements", "-", "source_state", ".",
    "array_names", ".", "used", "and", "then", "result_state", ".", "array_names", ".", "used", "=",
    "source_state", ".", "array_names", ".", "used", "+", "parsed", ",", "post", "=>", "valid_state",
    "(", "text", ",", "boolean_array_values_model", "'", "result", ")", "and", "then", "(", "if",
    "boolean_array_values_model", "'", "result", ".", "position", "/=", "0", "then",
    "boolean_array_values_model", "'", "result", ".", "position", ">=", "position", "and", "then",
    "boolean_array_values_model", "'", "result", "=", "(", "result_state", "with", "delta",
    "position", "=>", "boolean_array_values_model", "'", "result", ".", "position", ",",
    "direct_callees", "=>", "boolean_array_values_model", "'", "result", ".", "direct_callees", ",",
    "direct_uses", "=>", "names", ".", "with_validity_query", "(", "result_state", ".",
    "direct_uses", ",", "boolean_array_values_model", "'", "result", ".", "direct_uses", "(",
    "names", ".", "validity_call", ")", ")", ",", "array_names", "=>", "(", "result_state", ".",
    "array_names", "with", "delta", "used", "=>", "source_state", ".", "array_names", ".", "used",
    "+", "length", ",", "values", "=>", "boolean_array_values_model", "'", "result", ".",
    "array_names", ".", "values", ")", ")", "and", "then", "(", "for", "all", "slot", "in", "1",
    "..", "result_state", ".", "array_names", ".", "used", "=>", "boolean_array_values_model", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", "=", "result_state", ".",
    "array_names", ".", "values", "(", "slot", ")", ")", "and", "then", "(", "for", "all", "slot",
    "in", "result_state", ".", "array_names", ".", "used", "+", "1", "..", "source_state", ".",
    "array_names", ".", "used", "+", "length", "=>", "boolean_array_values_model", "'", "result",
    ".", "array_names", ".", "values", "(", "slot", ")", "=", "(", "0", ",", "0", ")", ")", ")", ",",
    "subprogram_variant", "=>", "(", "decreases", "=>", "length", "-", "parsed", ")"]

theorem boolean_model : Kind.boolean.modelContract = booleanModelTokens := by
  rw [Kind.modelContract, boolean_model_post]
  simp only [booleanModelTokens, booleanModelPostTokens, Kind.signature, Kind.boundsFormal, Kind.contractInputs, leaf_9, leaf_10, leaf_24, leaf_26, leaf_27, leaf_28, leaf_29, leaf_30, leaf_31, leaf_32, leaf_33] <;> rfl

def booleanExecutableTokens : List String :=
  [
    "(", "text", ":", "string", ";", "source_state", ",", "result_state", ":", "parser_state", ";",
    "position", ":", "literal_position", ";", "length", ",", "parsed", ":", "array_bindings", ".",
    "element_count", ";", "mask_first", ",", "mask_after", ":", "literal_position", ";", "catalog",
    ":", "function_catalog", ")", "return", "parser_state", "with", "global", "=>", "null", ",",
    "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1",
    "..", "max_source_length", "and", "then", "valid_function_catalog", "(", "text", ",", "catalog",
    ")", "and", "then", "valid_state", "(", "text", ",", "source_state", ")", "and", "then",
    "valid_state", "(", "text", ",", "result_state", ")", "and", "then", "position", "<=", "text",
    "'", "last", "+", "1", "and", "then", "parsed", "<=", "length", "and", "then",
    "valid_name_state", "(", "text", ",", "mask_first", ",", "mask_after", ")", "and", "then",
    "length", "<=", "array_bindings", ".", "max_elements", "-", "source_state", ".", "array_names",
    ".", "used", "and", "then", "result_state", ".", "array_names", ".", "used", "=", "source_state",
    ".", "array_names", ".", "used", "+", "parsed", ",", "post", "=>", "(", "runtime", "=>",
    "valid_state", "(", "text", ",", "boolean_array_values_at", "'", "result", ")", "and", "then",
    "(", "if", "boolean_array_values_at", "'", "result", ".", "position", "/=", "0", "then",
    "boolean_array_values_at", "'", "result", ".", "position", ">=", "position", "and", "then",
    "boolean_array_values_at", "'", "result", "=", "(", "result_state", "with", "delta", "position",
    "=>", "boolean_array_values_at", "'", "result", ".", "position", ",", "direct_callees", "=>",
    "boolean_array_values_at", "'", "result", ".", "direct_callees", ",", "direct_uses", "=>",
    "names", ".", "with_validity_query", "(", "result_state", ".", "direct_uses", ",",
    "boolean_array_values_at", "'", "result", ".", "direct_uses", "(", "names", ".", "validity_call",
    ")", ")", ",", "array_names", "=>", "(", "result_state", ".", "array_names", "with", "delta",
    "used", "=>", "source_state", ".", "array_names", ".", "used", "+", "length", ",", "values",
    "=>", "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values", ")", ")",
    "and", "then", "(", "for", "all", "slot", "in", "1", "..", "result_state", ".", "array_names",
    ".", "used", "=>", "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values",
    "(", "slot", ")", "=", "result_state", ".", "array_names", ".", "values", "(", "slot", ")", ")",
    "and", "then", "(", "for", "all", "slot", "in", "result_state", ".", "array_names", ".", "used",
    "+", "1", "..", "source_state", ".", "array_names", ".", "used", "+", "length", "=>",
    "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")",
    "=", "(", "0", ",", "0", ")", ")", ")", ",", "static", "=>", "boolean_array_values_at", "'",
    "result", "=", "boolean_array_values_model", "(", "text", ",", "source_state", ",",
    "result_state", ",", "position", ",", "length", ",", "parsed", ",", "mask_first", ",",
    "mask_after", ",", "catalog", ")", "and", "then", "same_parser_state", "(",
    "boolean_array_values_at", "'", "result", ",", "boolean_array_values_model", "(", "text", ",",
    "source_state", ",", "result_state", ",", "position", ",", "length", ",", "parsed", ",",
    "mask_first", ",", "mask_after", ",", "catalog", ")", ")", ")"]

theorem boolean_executable : Kind.boolean.executableContract = booleanExecutableTokens := by
  rw [Kind.executableContract, boolean_executable_post]
  simp only [booleanExecutableTokens, booleanExecutablePostTokens, Kind.signature, Kind.boundsFormal, Kind.boundsActual, Kind.contractInputs, Kind.model, Kind.executable, leaf_9, leaf_10, leaf_24, leaf_26, leaf_27, leaf_28, leaf_29, leaf_30, leaf_34, leaf_35, leaf_36, leaf_37, leaf_38, leaf_39, leaf_40] <;> rfl

end Silver.ScalarFunctions.Initializers.NativeArrayModels.SourceNormalization
