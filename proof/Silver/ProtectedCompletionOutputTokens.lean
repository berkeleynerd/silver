module

public import Silver.ProtectedCompletionSource
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion.Native.Candidate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Check the complete output-prefix token witness after tokenizing each
physical source line separately. The enclosing candidate still compares the
assembled stages to the uniquely selected original completion procedure. -/
theorem outputTokens_eq : outputTokens = [
  "if", "item", ".", "count", ">", "0", "then", "for", "i", "in", "item", ".", "formal_first", "..",
  "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", "loop", "pragma", "loop_invariant", "(", "valid_state",
  "(", "text", ",", "frame", ")", "and", "then", "frame", ".", "position", ">", "0", ")", ";",
  "formal", ":=", "info", ".", "parameters", "(", "i", ")", ";", "if", "formal", ".", "mode", "=",
  "procedures", ".", "output", "then", "if", "not", "packages", ".", "valid_name", "(", "text", ",", "formal", ".",
  "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "first", ":=",
  "skip_at", "(", "text", ",", "frame", ".", "position", ")", ";", "last", ":=", "name_after", "(", "text",
  ",", "first", ")", ";", "if", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first",
  ",", "last", ")", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return",
  ";", "end", "if", ";", "value_first", ":=", "take_token", "(", "text", ",", "last", ",", "assignment", ")",
  ";", "declare", "context", ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "false",
  ",", "false", ")", ")", "with", "delta", "declaration_count", "=>", "0", ")", ";", "begin", "declare", "getter",
  ":", "constant", "scalar_expressions", ".", "expression_result", ":=", "read_user_call", "(", "text", ",", "context", ",", "value_first", ",",
  "initial_flow", "(", "context", ")", ",", "catalog", ",", "formal", ".", "kind", ",", "ordinary_input", ",", "array_bindings",
  ".", "empty_values", ",", "protected_getter", "=>", "true", ")", ";", "begin", "if", "getter", ".", "after", "/=",
  "0", "then", "if", "formal", ".", "kind", "=", "functions", ".", "integer_kind", "and", "then", "(", "scalars",
  ".", "is_empty", "(", "getter", ".", "bounds", ")", "or", "else", "not", "included", "(", "getter", ".",
  "bounds", ",", "formal", ".", "bounds", ")", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "value_after", ":=", "getter", ".", "after", ";", "prefix_acquires", ":=", "true", ";", "reads",
  ":=", "packages", ".", "union", "(", "reads", ",", "getter", ".", "reads", ".", "state_reads", ")", ";",
  "prefix_callees", ":=", "packages", ".", "union_callees", "(", "prefix_callees", ",", "getter", ".", "reads", ".", "direct_callees", ")",
  ";", "else", "declare", "value", ":", "constant", "input_result", ":=", "read_function_input", "(", "text", ",", "context", ",",
  "value_first", ",", "initial_flow", "(", "context", ")", ",", "catalog", ",", "(", "formal", ".", "body_name", ".",
  "first", ",", "formal", ".", "body_name", ".", "after", ",", "formal", ".", "kind", ",", "formal", ".",
  "bounds", ",", "0", ")", ",", "ordinary_input", ",", "array_bindings", ".", "empty_values", ")", ";", "begin", "value_after",
  ":=", "value", ".", "after", ";", "reads", ":=", "packages", ".", "union", "(", "reads", ",", "value",
  ".", "reads", ".", "state_reads", ")", ";", "prefix_callees", ":=", "packages", ".", "union_callees", "(", "prefix_callees", ",",
  "value", ".", "reads", ".", "direct_callees", ")", ";", "end", ";", "end", "if", ";", "end", ";",
  "end", ";", "following", ":=", "take_token", "(", "text", ",", "value_after", ",", "semicolon", ")", ";", "if",
  "following", "<=", "frame", ".", "position", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "frame", ".", "position", ":=", "following", ";", "initialized", ":=", "true", ";", "end", "if", ";",
  "end", "loop", ";", "for", "i", "in", "item", ".", "formal_first", "..", "item", ".", "formal_first", "+",
  "item", ".", "count", "-", "1", "loop", "formal", ":=", "info", ".", "parameters", "(", "i", ")",
  ";", "if", "formal", ".", "mode", "=", "procedures", ".", "output", "then", "if", "not", "packages", ".",
  "valid_name", "(", "text", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return",
  ";", "end", "if", ";", "mark", ":=", "(", "formal", ".", "body_type_name", ",", "formal", ".", "body_type_name",
  ".", "after", ",", "formal", ".", "kind", ",", "formal", ".", "bounds", ",", "formal", ".", "type_identity",
  ")", ";", "append_package_formal", "(", "frame", ",", "formal", ".", "body_name", ",", "mark", ",", "formal", ".",
  "mode", ")", ";", "if", "frame", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";",
  "return", ";", "end", "if", ";", "end", "if", ";", "end", "loop", ";", "end", "if", ";"
] := by decide +kernel

end Silver.Packages.ProtectedObjects.Completion.Native.Candidate
