module

public import Silver.ComposeBoundIntegerReaderSource
import all Init.Data.Repr

@[expose] public section

namespace Silver.Compose.BoundIntegerReader
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def candidate : List String := [
  "function", "scalar_constraint_at", "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "scalar_names", ":", "scalar_expressions", ".", "environment",
  ";", "base_bounds", ":", "scalars", ".", "interval", ":=", "scalars", ".", "full", ";", "arrays", ":", "array_bindings", ".", "metadata",
  ":=", "array_bindings", ".", "empty_metadata", ")", "return", "scalar_constraint_result", "is", "(", "declare", "range_after", ":", "constant", "literal_position", ":=", "take_token",
  "(", "text", ",", "position", ",", "range_keyword", ")", ";", "low", ":", "constant", "scalar_expressions", ".", "expression_result", ":=", "read_integer_expression",
  "(", "text", ",", "range_after", ",", "scalar_names", ",", "arrays", "=>", "arrays", ")", ";", "delimiter_after", ":", "constant", "literal_position",
  ":=", "take_token", "(", "text", ",", "low", ".", "after", ",", "range_delimiter", ")", ";", "high", ":", "constant", "scalar_expressions",
  ".", "expression_result", ":=", "read_integer_expression", "(", "text", ",", "delimiter_after", ",", "scalar_names", ",", "arrays", "=>", "arrays", ")", ";",
  "begin", "(", "if", "range_after", "=", "0", "then", "(", "position", ",", "base_bounds", ")", "elsif", "low", ".", "after",
  "=", "0", "or", "else", "delimiter_after", "=", "0", "or", "else", "high", ".", "after", "=", "0", "or", "else",
  "not", "low", ".", "static", "or", "else", "not", "high", ".", "static", "or", "else", "scalars", ".", "is_empty", "(",
  "low", ".", "bounds", ")", "or", "else", "scalars", ".", "is_empty", "(", "high", ".", "bounds", ")", "or", "else",
  "low", ".", "bounds", ".", "lower", "/=", "low", ".", "bounds", ".", "upper", "or", "else", "high", ".", "bounds",
  ".", "lower", "/=", "high", ".", "bounds", ".", "upper", "or", "else", "high", ".", "bounds", ".", "lower", "<",
  "low", ".", "bounds", ".", "lower", "or", "else", "low", ".", "bounds", ".", "lower", "<", "base_bounds", ".", "lower",
  "or", "else", "high", ".", "bounds", ".", "lower", ">", "base_bounds", ".", "upper", "then", "(", "0", ",", "scalars",
  ".", "empty", ")", "else", "(", "high", ".", "after", ",", "(", "low", ".", "bounds", ".", "lower", ",",
  "high", ".", "bounds", ".", "lower", ")", ")", ")", ")", ";", "function", "array_type_declaration_at", "(", "text", ":", "string",
  ";", "state", ":", "parser_state", ";", "arguments", ":", "boolean", ")", "return", "parser_state", "is", "first", ":", "constant", "literal_position",
  ":=", "skip_at", "(", "text", ",", "take_token", "(", "text", ",", "state", ".", "position", ",", "type_keyword", ")", ")",
  ";", "after", ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "first", ")", ";", "start", ":", "constant",
  "literal_position", ":=", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "after", ",",
  "is_keyword", ")", ",", "array_keyword", ")", ",", "left_parenthesis", ")", ";", "low", ":", "constant", "scalar_expressions", ".", "expression_result", ":=",
  "read_integer_expression", "(", "text", ",", "start", ",", "state", ".", "scalar_names", ",", "arrays", "=>", "state", ".", "array_names", ".",
  "names", ")", ";", "high", ":", "constant", "scalar_expressions", ".", "expression_result", ":=", "read_integer_expression", "(", "text", ",", "take_token", "(",
  "text", ",", "low", ".", "after", ",", "range_delimiter", ")", ",", "state", ".", "scalar_names", ",", "arrays", "=>", "state",
  ".", "array_names", ".", "names", ")", ";", "component", ":", "constant", "scalar_constraint_result", ":=", "scalar_type_at", "(", "text", ",", "state",
  ",", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "high", ".", "after", ",", "right_parenthesis", ")", ",",
  "of_keyword", ")", ")", ";", "following", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",", "component", ".", "after",
  ",", "semicolon", ")", ";", "begin", "if", "start", "=", "0", "or", "else", "following", "<=", "state", ".", "position",
  "or", "else", "state", ".", "pure", "or", "else", "not", "new_name_allowed", "(", "text", ",", "state", ",", "first", ",",
  "after", ",", "arguments", ")", "or", "else", "name_is", "(", "text", ",", "first", ",", "after", ",", "\"integer\"", ")",
  "or", "else", "state", ".", "array_names", ".", "names", ".", "types", ".", "count", "=", "array_bindings", ".", "max_types", "or",
  "else", "low", ".", "after", "=", "0", "or", "else", "high", ".", "after", "=", "0", "or", "else", "component",
  ".", "after", "=", "0", "or", "else", "not", "low", ".", "static", "or", "else", "not", "high", ".", "static",
  "or", "else", "scalars", ".", "is_empty", "(", "low", ".", "bounds", ")", "or", "else", "scalars", ".", "is_empty", "(",
  "high", ".", "bounds", ")", "or", "else", "low", ".", "bounds", ".", "lower", "/=", "low", ".", "bounds", ".",
  "upper", "or", "else", "high", ".", "bounds", ".", "lower", "/=", "high", ".", "bounds", ".", "upper", "or", "else",
  "low", ".", "bounds", ".", "lower", ">", "high", ".", "bounds", ".", "lower", "or", "else", "scalars", ".", "wide",
  "(", "high", ".", "bounds", ".", "lower", ")", "-", "scalars", ".", "wide", "(", "low", ".", "bounds", ".",
  "lower", ")", ">=", "scalars", ".", "wide", "(", "array_bindings", ".", "max_elements", ")", "then", "return", "invalid_state", ";", "end",
  "if", ";", "return", "(", "state", "with", "delta", "position", "=>", "following", ",", "array_names", "=>", "(", "state", ".",
  "array_names", "with", "delta", "names", "=>", "(", "state", ".", "array_names", ".", "names", "with", "delta", "types", "=>", "(",
  "count", "=>", "state", ".", "array_names", ".", "names", ".", "types", ".", "count", "+", "1", ",", "items", "=>",
  "(", "state", ".", "array_names", ".", "names", ".", "types", ".", "items", "with", "delta", "state", ".", "array_names", ".",
  "names", ".", "types", ".", "count", "+", "1", "=>", "(", "first", ",", "after", ",", "(", "low", ".",
  "bounds", ".", "lower", ",", "high", ".", "bounds", ".", "lower", ")", ",", "component", ".", "bounds", ")", ")",
  ")", ")", ")", ",", "subtype_names", "=>", "(", "state", ".", "subtype_names", "with", "delta", "true_hidden", "=>", "state", ".",
  "subtype_names", ".", "true_hidden", "or", "else", "name_is", "(", "text", ",", "first", ",", "after", ",", "\"true\"", ")", ",",
  "false_hidden", "=>", "state", ".", "subtype_names", ".", "false_hidden", "or", "else", "name_is", "(", "text", ",", "first", ",", "after",
  ",", "\"false\"", ")", ",", "hidden_calls", "=>", "(", "for", "operation", "in", "names", ".", "operation_kind", "=>", "state", ".",
  "subtype_names", ".", "hidden_calls", "(", "operation", ")", "or", "else", "name_is", "(", "text", ",", "first", ",", "after", ",",
  "(", "case", "operation", "is", "when", "names", ".", "output_call", "=>", "\"put_line\"", ",", "when", "names", ".", "partial_output_call", "=>",
  "\"put\"", ",", "when", "names", ".", "argument_call", "=>", "\"first_or_default\"", ",", "when", "names", ".", "validity_call", "=>", "\"input_is_valid\"", ",",
  "when", "names", ".", "reject_call", "=>", "\"reject\"", ")", ")", ")", ")", ")", ";", "end", "array_type_declaration_at", ";"
]

theorem candidate_checked : Checked candidate where
  constraintCalls := by decide +kernel
  constraintBody := by decide +kernel
  arrayCalls := by
    simp only [arrayType, Expressions.arrayTypeDeclarationBody, StringNative.Body.render,
      StringNative.Command.list, List.foldr, StringNative.guard, StringNative.Command.render,
      StringNative.Command.renderElse]
    decide +kernel
  arrayBody := by
    simp only [arrayType, Expressions.arrayTypeDeclarationBody, StringNative.Body.render,
      StringNative.Command.list, List.foldr, StringNative.guard, StringNative.Command.render,
      StringNative.Command.renderElse]
    decide +kernel

end Silver.Compose.BoundIntegerReader
