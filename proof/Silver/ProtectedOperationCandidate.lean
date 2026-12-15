module

public import Silver.ProtectedOperationTokenWitnesses
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Resolution.Candidate
open SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def operationTokens : List String := [
  "function", "protected_operation_at", "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "catalog", ":", "function_catalog",
  ";", "position", ":", "literal_position", ";", "kind", ":", "packages", ".", "routine_kind", ")", "return", "protected_reference", "with",
  "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text",
  "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+",
  "1", "and", "then", "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_function_catalog", "(", "text",
  ",", "catalog", ")", ",", "post", "=>", "(", "if", "protected_operation_at", "'", "result", ".", "id", "=",
  "0", "then", "protected_operation_at", "'", "result", "=", "no_protected_reference", "else", "catalog", ".", "allows_protected_calls", "and", "then", "catalog",
  ".", "role", "in", "main_unit", "|", "package_routine", "and", "then", "protected_operation_at", "'", "result", ".", "id", "<=",
  "catalog", ".", "library_info", ".", "completed", "and", "then", "protected_operation_at", "'", "result", ".", "id", "<=", "catalog",
  ".", "library_info", ".", "protected_routine_count", "and", "then", "catalog", ".", "library_info", ".", "routines", "(", "protected_operation_at", "'",
  "result", ".", "id", ")", ".", "kind", "=", "kind", "and", "then", "protected_operation_at", "'", "result", ".",
  "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "is", "ref",
  ":", "scalar_expressions", ".", "name_reference", ";", "prefix", ",", "member", ":", "packages", ".", "name_span", ";", "begin",
  "if", "not", "catalog", ".", "allows_protected_calls", "or", "else", "catalog", ".", "role", "not", "in", "main_unit", "|",
  "package_routine", "or", "else", "catalog", ".", "library_info", ".", "protected_object", "=", "packages", ".", "no_name", "then", "return",
  "no_protected_reference", ";", "end", "if", ";", "ref", ":=", "scalar_expressions", ".", "read_reference", "(", "text", ",", "position",
  ")", ";", "prefix", ":=", "(", "ref", ".", "qualifier_first", ",", "ref", ".", "qualifier_after", ")", ";",
  "member", ":=", "(", "ref", ".", "first", ",", "ref", ".", "after", ")", ";", "if", "ref",
  ".", "after", "=", "0", "or", "else", "head_hidden", "(", "text", ",", "context", ",", "catalog", ",",
  "prefix", ",", "packages", ".", "no_name", ")", "then", "return", "no_protected_reference", ";", "elsif", "catalog", ".", "role",
  "=", "main_unit", "then", "if", "not", "packages", ".", "same_name", "(", "text", ",", "prefix", ",", "(",
  "catalog", ".", "library_info", ".", "name_first", ",", "catalog", ".", "library_info", ".", "name_after", ")", ")", "or",
  "else", "not", "packages", ".", "same_name", "(", "text", ",", "member", ",", "catalog", ".", "library_info", ".",
  "protected_object", ")", "then", "return", "no_protected_reference", ";", "end", "if", ";", "member", ".", "first", ":=", "skip_at",
  "(", "text", ",", "take_token", "(", "text", ",", "ref", ".", "after", ",", "dot", ")", ")",
  ";", "member", ".", "after", ":=", "name_after", "(", "text", ",", "member", ".", "first", ")", ";",
  "elsif", "not", "packages", ".", "same_name", "(", "text", ",", "prefix", ",", "catalog", ".", "library_info", ".",
  "protected_object", ")", "then", "return", "no_protected_reference", ";", "end", "if", ";", "if", "member", ".", "after", "<=",
  "position", "then", "return", "no_protected_reference", ";", "end", "if", ";", "for", "i", "in", "1", "..", "packages",
  ".", "routine_count_type", "'", "min", "(", "catalog", ".", "library_info", ".", "completed", ",", "catalog", ".", "library_info",
  ".", "protected_routine_count", ")", "loop", "if", "catalog", ".", "library_info", ".", "routines", "(", "i", ")", ".",
  "kind", "=", "kind", "and", "then", "packages", ".", "same_name", "(", "text", ",", "member", ",", "catalog",
  ".", "library_info", ".", "routines", "(", "i", ")", ".", "spec_name", ")", "then", "return", "(", "i",
  ",", "member", ".", "after", ")", ";", "end", "if", ";", "end", "loop", ";", "return", "no_protected_reference",
  ";", "end", "protected_operation_at", ";"
]

theorem operation_checked : Native.Checked operationTokens where
  header := by
    rw [TokenWitnesses.operation_header]
    decide +kernel
  content := by
    rw [TokenWitnesses.operation_body]
    decide +kernel

def getterTokens : List String := [
  "function", "call_function_head", "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "catalog", ":", "function_catalog",
  ";", "position", ":", "literal_position", ";", "mask", ":", "packages", ".", "name_span", ";", "protected_getter", ":", "boolean",
  ")", "return", "function_head", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=",
  "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=",
  "text", "'", "last", "+", "1", "and", "then", "valid_context", "(", "text", ",", "context", ")", "and",
  "then", "valid_function_catalog", "(", "text", ",", "catalog", ")", ",", "post", "=>", "(", "if", "call_function_head", "'",
  "result", ".", "origin", "=", "no_function", "then", "call_function_head", "'", "result", ".", "after", "=", "0", "else",
  "valid_function_head", "(", "catalog", ",", "call_function_head", "'", "result", ")", "and", "then", "call_function_head", "'", "result", ".",
  "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then",
  "(", "if", "not", "protected_getter", "then", "call_function_head", "'", "result", "=", "resolve_function", "(", "text", ",", "context",
  ",", "catalog", ",", "position", ",", "mask", ")", ")", "is", "ref", ":", "protected_reference", ";", "begin",
  "if", "not", "protected_getter", "then", "return", "resolve_function", "(", "text", ",", "context", ",", "catalog", ",", "position",
  ",", "mask", ")", ";", "end", "if", ";", "ref", ":=", "protected_operation_at", "(", "text", ",", "context",
  ",", "catalog", ",", "position", ",", "packages", ".", "function_routine", ")", ";", "return", "(", "if", "ref",
  ".", "id", "=", "0", "then", "no_function_head", "else", "(", "library_function", ",", "ref", ".", "after", ",",
  "ref", ".", "id", ")", ")", ";", "end", "call_function_head", ";"
]

theorem getter_checked : GetterHead.Checked getterTokens where
  header := by
    rw [TokenWitnesses.getter_header]
    decide +kernel
  body := by
    rw [TokenWitnesses.getter_body]
    decide +kernel


end Silver.Packages.ProtectedObjects.Resolution.Candidate
