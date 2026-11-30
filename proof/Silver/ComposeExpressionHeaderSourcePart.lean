module

public import Silver.ComposeExpressions
public import Silver.SourceDeclarations
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

/-! Focused kernel source check, reused by the complete source candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.SourceBridge.ContextSourceParts
open Silver.SourceBridge

theorem expression_header :
  functionHeader "expression_at" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":", "binding_environment", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor", ":=", "1", ")", "return", "expression_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "context_first", "<=", "text", "'", "last", "+", "1", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", ",", "post", "=>", "(", "static", "=>", "(", "expression_at", "'", "result", ".", "after", "=", "0", "or", "else", "expression_at", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "expression_at", "'", "result", "="] ++
      Expressions.expressionBody.render ++ [")", ")"]) := by decide +kernel

end Silver.Compose.SourceBridge.ContextSourceParts
