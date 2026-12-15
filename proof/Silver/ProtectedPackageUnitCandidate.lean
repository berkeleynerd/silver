module

public import Silver.ProtectedPackageUnit
public import Silver.ProtectedBodyTokenWitnesses
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.PackageUnit.Candidate
open ApplicationPackageBodies ApplicationPackageUnit.Native SourceBridge

/- Protected_Body_At declaration SHA256 64828f50279d67eb75568835ca635eabcbca7972ea23d352be7241ebdc06a8fb. -/
def protectedTokens : List String := [
  "procedure", "protected_body_at", "(", "text", ":", "string", ";", "outer", ":", "in", "out", "parser_state", ";", "info",
  ":", "in", "out", "packages", ".", "metadata", ")", "with", "global", "=>", "null", ",", "pre", "=>",
  "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length",
  "and", "then", "valid_state", "(", "text", ",", "outer", ")", ",", "post", "=>", "valid_state", "(", "text",
  ",", "outer", ")", "and", "then", "(", "outer", ".", "position", "=", "0", "or", "else", "outer",
  ".", "position", ">", "outer", ".", "position", "'", "old", ")", "is", "first", ":", "constant", "literal_position",
  ":=", "skip_at", "(", "text", ",", "package_word", "(", "text", ",", "package_word", "(", "text", ",", "outer",
  ".", "position", ",", "\"protected\"", ")", ",", "\"body\"", ")", ")", ";", "last", ":", "constant", "literal_position",
  ":=", "name_after", "(", "text", ",", "first", ")", ";", "inner", ":", "parser_state", ":=", "(", "outer",
  "with", "delta", "position", "=>", "take_token", "(", "text", ",", "last", ",", "is_keyword", ")", ")", ";",
  "name", ":", "packages", ".", "name_span", ";", "cell", ":", "packages", ".", "state_declaration", ";", "before", ",",
  "end_first", ",", "end_after", ":", "literal_position", ";", "begin", "if", "inner", ".", "position", "=", "0", "or",
  "else", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",",
  "info", ".", "protected_object", ")", "or", "else", "info", ".", "protected_state_count", "=", "0", "or", "else", "info",
  ".", "protected_state_count", "/=", "info", ".", "state_count", "or", "else", "info", ".", "protected_routine_count", "=", "0", "or",
  "else", "info", ".", "protected_routine_count", ">", "info", ".", "routine_count", "or", "else", "info", ".", "completed", "/=",
  "0", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "info", ".", "protected_body_name",
  ":=", "(", "first", ",", "last", ")", ";", "for", "i", "in", "1", "..", "info", ".",
  "protected_routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "inner", ")", "and", "then", "inner",
  ".", "position", ">", "0", ")", ";", "name", ":=", "info", ".", "routines", "(", "i", ")",
  ".", "spec_name", ";", "if", "not", "packages", ".", "valid_name", "(", "text", ",", "name", ")", "then",
  "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "inner", ":=", "hide_outer", "(", "text",
  ",", "inner", ",", "info", ",", "name", ")", ";", "if", "inner", ".", "position", "=", "0",
  "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "loop", ";", "for",
  "i", "in", "1", "..", "info", ".", "protected_state_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text",
  ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0", ")", ";", "cell", ":=",
  "info", ".", "states", "(", "i", ")", ";", "if", "not", "packages", ".", "valid_name", "(", "text",
  ",", "cell", ".", "name", ")", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "inner", ":=", "hide_outer", "(", "text", ",", "inner", ",", "info", ",", "cell", ".", "name",
  ")", ";", "if", "inner", ".", "position", "=", "0", "then", "outer", ":=", "invalid_state", ";", "return",
  ";", "end", "if", ";", "append_package_formal", "(", "inner", ",", "cell", ".", "name", ",", "(", "cell",
  ".", "type_name", ",", "cell", ".", "type_name", ".", "after", ",", "cell", ".", "kind", ",", "cell",
  ".", "declared_bounds", ",", "cell", ".", "type_identity", ")", ",", "procedures", ".", "input_output", ")", ";", "if",
  "inner", ".", "position", "=", "0", "or", "else", "not", "valid_state", "(", "text", ",", "inner", ")",
  "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "loop", ";", "while",
  "info", ".", "completed", "<", "info", ".", "protected_routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text",
  ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0", ")", ";", "pragma", "loop_variant",
  "(", "increases", "=>", "info", ".", "completed", ")", ";", "before", ":=", "inner", ".", "position", ";",
  "package_completion_at", "(", "text", ",", "inner", ",", "info", ")", ";", "if", "inner", ".", "position", "<=",
  "before", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "loop", ";",
  "end_first", ":=", "skip_at", "(", "text", ",", "take_token", "(", "text", ",", "inner", ".", "position", ",",
  "end_keyword", ")", ")", ";", "end_after", ":=", "name_after", "(", "text", ",", "end_first", ")", ";", "info",
  ".", "protected_body_end", ":=", "(", "end_first", ",", "end_after", ")", ";", "before", ":=", "take_token", "(", "text",
  ",", "end_after", ",", "semicolon", ")", ";", "if", "before", "<=", "outer", ".", "position", "or", "else",
  "not", "packages", ".", "same_name", "(", "text", ",", "info", ".", "protected_object", ",", "info", ".", "protected_body_end",
  ")", "then", "outer", ":=", "invalid_state", ";", "else", "outer", ".", "position", ":=", "before", ";", "end",
  "if", ";", "end", "protected_body_at", ";"]

/- Package_Body_At declaration SHA256 698b9f30e72cd9dccc1581a52555f7c57a5f908002c5af1f72c68ba354f868a9. -/
def unitTokens : List String := [
  "procedure", "package_body_at", "(", "text", ":", "string", ";", "exports", ":", "parser_state", ";", "info", ":", "in",
  "out", "packages", ".", "metadata", ";", "accepted", ":", "out", "boolean", ")", "with", "global", "=>", "null",
  ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in",
  "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "exports", ")", "and", "then", "info",
  ".", "units", "(", "units", ".", "package_body", ")", ".", "first", "<=", "text", "'", "last", "+",
  "1", "is", "clauses", ":", "constant", "names", ".", "context_result", ":=", "names", ".", "read_context", "(", "text",
  ",", "info", ".", "units", "(", "units", ".", "package_body", ")", ".", "first", ")", ";", "first",
  ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "package_word", "(", "text", ",", "package_word", "(",
  "text", ",", "clauses", ".", "after", ",", "\"package\"", ")", ",", "\"body\"", ")", ")", ";", "last",
  ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "first", ")", ";", "globals", ":", "parser_state",
  ":=", "(", "exports", "with", "delta", "context_first", "=>", "info", ".", "units", "(", "units", ".", "package_body",
  ")", ".", "first", ")", ";", "object", ":", "package_object_result", ";", "end_first", ",", "end_last", ",", "following",
  ",", "before", ":", "literal_position", ";", "begin", "accepted", ":=", "false", ";", "if", "not", "packages", ".",
  "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "(", "info", ".", "name_first",
  ",", "info", ".", "name_after", ")", ")", "then", "return", ";", "end", "if", ";", "info", ".",
  "io_loaded", ":=", "clauses", ".", "io_with", "or", "clauses", ".", "arguments_with", ";", "info", ".", "body_name_first", ":=",
  "first", ";", "info", ".", "body_name_after", ":=", "last", ";", "globals", ".", "position", ":=", "spark_pragma_after", "(",
  "text", ",", "take_token", "(", "text", ",", "last", ",", "is_keyword", ")", ")", ";", "if", "globals",
  ".", "position", "=", "0", "then", "return", ";", "end", "if", ";", "if", "info", ".", "protected_object",
  "/=", "packages", ".", "no_name", "then", "protected_body_at", "(", "text", ",", "globals", ",", "info", ")", ";",
  "if", "globals", ".", "position", "=", "0", "then", "return", ";", "end", "if", ";", "end", "if",
  ";", "while", "take_token", "(", "text", ",", "globals", ".", "position", ",", "function_keyword", ")", "=", "0",
  "and", "then", "take_token", "(", "text", ",", "globals", ".", "position", ",", "procedure_keyword", ")", "=", "0",
  "and", "then", "take_token", "(", "text", ",", "globals", ".", "position", ",", "end_keyword", ")", "=", "0",
  "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "globals", ")", "and", "then", "globals", ".",
  "position", ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "globals", ".", "position", ")",
  ";", "if", "info", ".", "state_count", "=", "packages", ".", "max_states", "then", "return", ";", "end", "if",
  ";", "before", ":=", "globals", ".", "position", ";", "object", ":=", "package_object_at", "(", "text", ",", "globals",
  ",", "info", ")", ";", "if", "object", ".", "frame", ".", "position", "<=", "before", "or", "else",
  "object", ".", "constant_object", "then", "return", ";", "end", "if", ";", "info", ".", "state_count", ":=", "info",
  ".", "state_count", "+", "1", ";", "info", ".", "states", "(", "info", ".", "state_count", ")", ":=",
  "state_declaration", "(", "object", ")", ";", "globals", ":=", "object", ".", "frame", ";", "end", "loop", ";",
  "while", "info", ".", "completed", "<", "info", ".", "routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(",
  "text", ",", "globals", ")", "and", "then", "globals", ".", "position", ">", "0", ")", ";", "pragma",
  "loop_variant", "(", "increases", "=>", "info", ".", "completed", ")", ";", "before", ":=", "globals", ".", "position",
  ";", "package_completion_at", "(", "text", ",", "globals", ",", "info", ")", ";", "if", "globals", ".", "position",
  "<=", "before", "then", "return", ";", "end", "if", ";", "end", "loop", ";", "end_first", ":=", "skip_at",
  "(", "text", ",", "take_token", "(", "text", ",", "globals", ".", "position", ",", "end_keyword", ")", ")",
  ";", "end_last", ":=", "name_after", "(", "text", ",", "end_first", ")", ";", "following", ":=", "take_token", "(",
  "text", ",", "end_last", ",", "semicolon", ")", ";", "accepted", ":=", "packages", ".", "same_name", "(", "text",
  ",", "(", "end_first", ",", "end_last", ")", ",", "(", "info", ".", "name_first", ",", "info", ".",
  "name_after", ")", ")", "and", "then", "following", "/=", "0", "and", "then", "skip_at", "(", "text", ",",
  "following", ")", "=", "text", "'", "last", "+", "1", ";", "end", "package_body_at", ";"]

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem protected_checked : BodyFrame.Native.Checked protectedTokens where
  declaration := by decide +kernel
  body := by
    rw [BodyFrame.Native.TokenWitnesses.render_eq]
    decide +kernel

theorem header : procedureHeader "package_body_at" "is" unitTokens = some SourceChecks.unitHeader := by decide +kernel

theorem code : SourceChecks.ordinaryProcedure "package_body_at" unitTokens = some (currentBody.render functionNames) := by
  simp only [currentBody, ApplicationPackageProcedure.Body.render, currentCommands, body,
    prefixCommands, protectedCommands, footerCommands, objectLoopBody, routineLoopBody,
    ApplicationPackageProcedure.Command.list, List.foldr, ApplicationPackageProcedure.Command.render,
    ApplicationPackageProcedure.Command.renderElse]
  decide +kernel

end Silver.Packages.ProtectedObjects.PackageUnit.Candidate
