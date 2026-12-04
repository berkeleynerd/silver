module

public import Silver.ApplicationAdmissionChargeSourceShape
import all Init.Data.Repr

@[expose] public section

/-! Exact Charge_Unit fragment from frozen Output_Profile SHA256
93c19462656fac3566e665438537cd9a2de87f9ef7213bd007b371ccbf1af1f3.
Fragment SHA256 (without trailing newline):
99886e0ddad52e326928dd0fcc4fabacd500b0e9cd14898f5eadd69916708600.
The actual whole-source extraction is a separate checkpoint. -/
namespace Silver.ApplicationAdmission.Charge.SourceChecks

set_option maxRecDepth 10000

def candidateTokens : List String := [
  "procedure", "charge_unit", "(", "text", ":", "string", ";", "remaining", ":", "in", "out", "concatenation_count",
  ";", "accepted", ":", "out", "boolean", ")", "with", "global", "=>", "null", ",", "pre",
  "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in",
  "1", "..", "max_source_length", "is", "position", ":", "cursor", ":=", "1", ";", "first", ",",
  "after_name", ",", "after_character", ":", "literal_position", ";", "number", ":", "silver_scalar_literals", ".", "literal_result", ";",
  "quoted", ":", "value_result", ";", "charge", ":", "boolean", ";", "begin", "accepted", ":=", "false",
  ";", "loop", "pragma", "loop_invariant", "(", "position", "<=", "text", "'", "last", "+", "1",
  ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "position", ")", ";", "first", ":=",
  "skip_at", "(", "text", ",", "position", ")", ";", "if", "first", "=", "0", "then",
  "return", ";", "end", "if", ";", "if", "first", ">", "text", "'", "last", "then",
  "accepted", ":=", "true", ";", "return", ";", "end", "if", ";", "after_character", ":=", "character_literal_after",
  "(", "text", ",", "first", ")", ";", "after_name", ":=", "name_after", "(", "text", ",",
  "first", ")", ";", "number", ":=", "silver_scalar_literals", ".", "read_integer", "(", "text", ",", "first",
  ")", ";", "charge", ":=", "false", ";", "if", "after_character", "/=", "0", "then", "position",
  ":=", "after_character", ";", "elsif", "text", "(", "first", ")", "=", "character", "'", "val",
  "(", "34", ")", "then", "quoted", ":=", "literal_at", "(", "text", ",", "first", ")",
  ";", "if", "quoted", ".", "after", "=", "0", "then", "return", ";", "end", "if",
  ";", "position", ":=", "quoted", ".", "after", ";", "elsif", "after_name", "/=", "0", "then",
  "charge", ":=", "name_is", "(", "text", ",", "first", ",", "after_name", ",", "\"mod\"", ")",
  "or", "else", "name_is", "(", "text", ",", "first", ",", "after_name", ",", "\"rem\"", ")",
  "or", "else", "name_is", "(", "text", ",", "first", ",", "after_name", ",", "\"abs\"", ")",
  ";", "position", ":=", "after_name", ";", "elsif", "number", ".", "after", "/=", "0", "then",
  "position", ":=", "number", ".", "after", ";", "elsif", "text", "(", "first", ")", "=",
  "'/'", "and", "then", "first", "<", "text", "'", "last", "and", "then", "text", "(",
  "first", "+", "1", ")", "=", "'='", "then", "position", ":=", "first", "+", "2",
  ";", "else", "charge", ":=", "text", "(", "first", ")", "in", "'&'", "|", "'+'",
  "|", "'-'", "|", "'*'", "|", "'/'", ";", "position", ":=", "first", "+", "1",
  ";", "end", "if", ";", "if", "charge", "then", "if", "remaining", "=", "0", "then",
  "return", ";", "end", "if", ";", "remaining", ":=", "remaining", "-", "1", ";", "end",
  "if", ";", "end", "loop", ";", "end", "charge_unit", ";"]

theorem candidate_checked : Checked candidateTokens where
  tree := checked_tree
  header := by decide +kernel
  body := by
    simp only [Charge.body, Control.Body.render, iteration, select, decrement,
      Control.Statement.list, List.foldr, Control.Statement.render, Control.Statement.renderElse]
    decide +kernel

end Silver.ApplicationAdmission.Charge.SourceChecks
