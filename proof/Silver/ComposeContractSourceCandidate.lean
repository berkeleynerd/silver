module

public import Silver.ScalarInitializerMainDispatch
public import Silver.ScalarInitializerNativeInteger
public import Silver.ScalarInitializerNativeTextObjects
public import Silver.SourceDeclarations
public import Silver.NativeTypeSpanSourceParts
public import Silver.ComposeArrayDeclarationSource
public import Silver.ComposeContracts
public import Silver.ComposeExpressionHeaderSourcePart
public import Silver.ComposeBooleanDeclarationSource
public import Silver.ReviewedOutputShape
public import Silver.ScalarOutputTextContractsFragment
public import Silver.ScalarOutputTextWorkerFragment
public import Silver.ScalarOutputLiteralSource
import all Init.Data.Repr

@[expose] public section

/-! Kernel source-shape checks for one independent part of the complete
Compose candidate. The facade transports every part to authoritative tokens. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.SourceBridge
open Silver.SourceBridge ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers

abbrev RefinementFor (bodyTokens : List String) : Prop :=
  functionHeader "scalar_constraint_at" ";" bodyTokens = some
    (["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ";", "base_bounds", ":", "scalars", ".", "interval", ":=", "scalars", ".", "full", ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ")", "return", "scalar_constraint_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", ",", "post", "=>", "scalar_constraint_at", "'", "result", ".", "after", "=", "0", "or", "else", "scalar_constraint_at", "'", "result", ".", "after", "in", "position", "..", "text", "'", "last", "+", "1"]) ∧
  functionHeader "image_at" ";" bodyTokens = some (NativeText.Contracts.AtomHelper.specification .image) ∧
  functionHeader "string_declaration_at" ";" bodyTokens = some (NativeTextObjects.signature ++ NativeTextObjects.aspects "string_declaration_at") ∧
  functionHeader "scalar_declaration_at" ";" bodyTokens = some NativeInteger.declarationContract ∧
  functionHeader "call_after" ";" bodyTokens = some (["(", "text", ":", "string", ";", "environment", ":", "binding_environment", ";", "position", ":", "literal_position", ";", "operation", ":", "names", ".", "operation_kind", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "subtype_hidden", ":", "boolean", ":=", "false", ";", "booleans", ":", "boolean_environment", ":=", "empty_booleans", ";", "context_first", ":", "cursor", ":=", "1", ";", "package_first", ",", "package_after", ":", "literal_position", ":=", "0", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "environment", ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", "and", "then", "valid_booleans", "(", "text", ",", "booleans", ")", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "context_first", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "package_first", ",", "package_after", ")", ",", "post", "=>", "call_after", "'", "result", "=", "0", "or", "else", "call_after", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1"]) ∧
  functionHeader "skip_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "skip_at", "'", "result", "<=", "text", "'", "last", "+", "1", "and", "then", "(", "skip_at", "'", "result", "=", "(", "if", "position", "=", "0", "then", "0", "else", "trivia_end", "(", "text", ",", "position", ")", ")", ")", ")"]) ∧
  functionHeader "name_after" ";" bodyTokens = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "(", "name_after", "'", "result", "=", "0", "or", "else", "name_after", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "name_after", "'", "result", "=", "(", "if", "position", "=", "0", "then", "0", "else", "identifier_end", "(", "text", ",", "position", ")", ")", ")", ")"]) ∧
  functionHeader "take_token" ";" bodyTokens = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "token", ":", "token_kind", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "(", "take_token", "'", "result", "=", "0", "or", "else", "take_token", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "take_token", "'", "result", "=", "fixed_after", "(", "text", ",", "position", ",", "token", ")", ")", ")"]) ∧
  functionHeader "lookup_name" ";" bodyTokens = some (["(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "first", ",", "after", ":", "literal_position", ")", "return", "binding_count", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "lookup_name", "'", "result", "<=", "names", ".", "count", "and", "then", "(", "lookup_name", "'", "result", "=", "(", "if", "first", "=", "0", "or", "else", "after", "<=", "first", "then", "0", "else", "lookup_from", "(", "text", ",", "names", ",", "first", ",", "after", ",", "1", ")", ")", ")", ")"]) ∧
  functionHeader "literal_at" ";" bodyTokens = some NativeText.LiteralSource.specification ∧
  functionHeader "read_declarations" ";" bodyTokens = some MainDispatch.readContract ∧
  functionHeader "expression_at" ";" bodyTokens = some (NativeText.WorkerSource.expressionSpecification) ∧
  functionHeader "capacity_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "(", "static", "=>", "valid_state", "(", "text", ",", "capacity_at", "'", "result", ")", "and", "then", "capacity_at", "'", "result", "=", "(", "if", "state", ".", "position", "=", "0", "then", "invalid_state", "elsif", "decimal_at", "(", "text", ",", "trivia_end", "(", "text", ",", "state", ".", "position", ")", ")", ".", "after", "=", "0", "then", "invalid_state", "else", "(", "state", "with", "delta", "position", "=>", "decimal_at", "(", "text", ",", "trivia_end", "(", "text", ",", "state", ".", "position", ")", ")", ".", "after", ",", "capacity", "=>", "decimal_at", "(", "text", ",", "trivia_end", "(", "text", ",", "state", ".", "position", ")", ")", ".", "value", ")", ")", ")"]) ∧
  functionHeader "step" ";" bodyTokens = some (["(", "text", ":", "string", ";", "form", ":", "form_kind", ";", "token", ":", "token_kind", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "step", "'", "result", ")"]) ∧
  functionHeader "declaration_at" ";" bodyTokens = some MainDispatch.declarationContract ∧
  functionHeader "argument_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "argument_at", "'", "result", ")"]) ∧
  functionHeader "value_at" ";" bodyTokens = some (NativeText.Contracts.AtomHelper.specification .value) ∧
  functionHeader "expression_step" ";" bodyTokens = some (NativeText.WorkerSource.stepSpecification) ∧
  functionHeader "target_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "same_target", ":", "boolean", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "target_at", "'", "result", ")"]) ∧
  functionHeader "dynamic_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "dynamic_at", "'", "result", ")"]) ∧
  functionHeader "assignment_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "assignment_at", "'", "result", ")"]) ∧
  functionHeader "output_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "output_at", "'", "result", ")"]) ∧
  functionHeader "declarations_at" ";" bodyTokens = some MainDispatch.declarationsContract ∧
  functionHeader "lookup_from" ";" bodyTokens = some (["(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "first", ",", "after", ":", "cursor", ";", "index", ":", "positive", ")", "return", "binding_count", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "first", "<", "after", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "index", "<=", "names", ".", "count", "+", "1", ",", "post", "=>", "lookup_from", "'", "result", "<=", "names", ".", "count", ",", "subprogram_variant", "=>", "(", "increases", "=>", "index", ")"]) ∧
  functionHeader "expression_tail" ";" bodyTokens = some (NativeText.WorkerSource.tailSpecification) ∧
  functionHeader "work_tail" ";" bodyTokens = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "remaining", ":", "concatenation_count", ")", "return", "boolean", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-", "position", ")"]) ∧
  functionHeader "within_work_budget" ";" bodyTokens = some (["(", "text", ":", "string", ")", "return", "boolean", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", ",", "post", "=>", "(", "static", "=>", "within_work_budget", "'", "result", "=", "work_tail", "(", "text", ",", "1", ",", "max_concatenations", ")", ")"]) ∧
  functionHeader "comparison_at" ";" bodyTokens = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "comparison_at", "'", "result", ")"]) ∧
  functionHeader "fits" ";" bodyTokens = some (["(", "value", ":", "expression_result", ";", "capacity", ":", "capacity_value", ")", "return", "boolean", "with", "global", "=>", "null"]) ∧
  functionHeader "lookup_subtype_model" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "index", ":", "subtype_count", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_subtypes", "(", "text", ",", "subtypes", ")", "and", "then", "index", "<=", "subtypes", ".", "count", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "qualifier_first", ",", "qualifier_after", ")", ",", "post", "=>", "lookup_subtype_model", "'", "result", "<=", "index", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "index", ")"]) ∧
  functionHeader "lookup_subtype_model" "is" bodyTokens =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "index", ":", "subtype_count", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count"]) ∧
  functionHeader "lookup_subtype" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_subtypes", "(", "text", ",", "subtypes", ")", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "qualifier_first", ",", "qualifier_after", ")", ",", "post", "=>", "(", "runtime", "=>", "lookup_subtype", "'", "result", "<=", "subtypes", ".", "count", ",", "static", "=>", "lookup_subtype", "'", "result", "=", "lookup_subtype_model", "(", "text", ",", "subtypes", ",", "first", ",", "after", ",", "subtypes", ".", "count", ",", "qualifier_first", ",", "qualifier_after", ")", ")"]) ∧
  functionHeader "lookup_subtype" "is" bodyTokens =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count"]) ∧
  functionHeader "scalar_type_at" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "position", ":", "literal_position", ")", "return", "scalar_constraint_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "runtime", "=>", "scalar_type_at", "'", "result", ".", "after", "=", "0", "or", "else", "(", "scalar_type_at", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", "and", "then", "not", "scalars", ".", "is_empty", "(", "scalar_type_at", "'", "result", ".", "bounds", ")", ")", ",", "static", "=>", "(", "if", "scalar_type_at", "'", "result", ".", "after", "/=", "0", "then", "position", ">", "0", "and", "then", "skip_at", "(", "text", ",", "position", ")", "<", "scalar_type_at", "'", "result", ".", "after", ")", ")"]) ∧
  functionHeader "scalar_type_at" "is" bodyTokens =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "position", ":", "literal_position", ")", "return", "scalar_constraint_result"]) ∧
  functionHeader "subtype_declaration_at" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "arguments", ":", "boolean", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "subtype_declaration_at", "'", "result", ")", "and", "then", "(", "subtype_declaration_at", "'", "result", ".", "position", "=", "0", "or", "else", "subtype_declaration_at", "'", "result", ".", "position", ">", "state", ".", "position", ")"]) ∧
  functionHeader "subtype_declaration_at" "is" bodyTokens =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "arguments", ":", "boolean", ")", "return", "parser_state"])

private theorem refinement_call_after :
  functionHeader "call_after" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "environment", ":", "binding_environment", ";", "position", ":", "literal_position", ";", "operation", ":", "names", ".", "operation_kind", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=", "scalar_expressions", ".", "empty_environment", ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ";", "subtype_hidden", ":", "boolean", ":=", "false", ";", "booleans", ":", "boolean_environment", ":=", "empty_booleans", ";", "context_first", ":", "cursor", ":=", "1", ";", "package_first", ",", "package_after", ":", "literal_position", ":=", "0", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "environment", ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", "and", "then", "valid_booleans", "(", "text", ",", "booleans", ")", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "context_first", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "package_first", ",", "package_after", ")", ",", "post", "=>", "call_after", "'", "result", "=", "0", "or", "else", "call_after", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1"]) := by decide +kernel

private theorem refinement_fact_05 :
  functionHeader "skip_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "skip_at", "'", "result", "<=", "text", "'", "last", "+", "1", "and", "then", "(", "skip_at", "'", "result", "=", "(", "if", "position", "=", "0", "then", "0", "else", "trivia_end", "(", "text", ",", "position", ")", ")", ")", ")"]) := by decide +kernel

private theorem refinement_fact_06 :
  functionHeader "name_after" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "(", "name_after", "'", "result", "=", "0", "or", "else", "name_after", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "name_after", "'", "result", "=", "(", "if", "position", "=", "0", "then", "0", "else", "identifier_end", "(", "text", ",", "position", ")", ")", ")", ")"]) := by decide +kernel

private theorem refinement_fact_07 :
  functionHeader "take_token" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "token", ":", "token_kind", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "(", "take_token", "'", "result", "=", "0", "or", "else", "take_token", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "take_token", "'", "result", "=", "fixed_after", "(", "text", ",", "position", ",", "token", ")", ")", ")"]) := by decide +kernel

private theorem refinement_fact_08 :
  functionHeader "lookup_name" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "first", ",", "after", ":", "literal_position", ")", "return", "binding_count", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "lookup_name", "'", "result", "<=", "names", ".", "count", "and", "then", "(", "lookup_name", "'", "result", "=", "(", "if", "first", "=", "0", "or", "else", "after", "<=", "first", "then", "0", "else", "lookup_from", "(", "text", ",", "names", ",", "first", ",", "after", ",", "1", ")", ")", ")", ")"]) := by decide +kernel

private theorem refinement_fact_09 :
  functionHeader "literal_at" ";" Output.SourceShape.outputImplementation = some NativeText.LiteralSource.specification := by decide +kernel

private theorem refinement_fact_10 :
  functionHeader "read_declarations" ";" Output.SourceShape.outputImplementation = some MainDispatch.readContract := by decide +kernel

private theorem refinement_fact_11 :
  functionHeader "expression_at" ";" Output.SourceShape.outputImplementation = some (NativeText.WorkerSource.expressionSpecification) := ContextSourceParts.expression_header

private theorem refinement_fact_12 :
  functionHeader "capacity_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "(", "static", "=>", "valid_state", "(", "text", ",", "capacity_at", "'", "result", ")", "and", "then", "capacity_at", "'", "result", "=", "(", "if", "state", ".", "position", "=", "0", "then", "invalid_state", "elsif", "decimal_at", "(", "text", ",", "trivia_end", "(", "text", ",", "state", ".", "position", ")", ")", ".", "after", "=", "0", "then", "invalid_state", "else", "(", "state", "with", "delta", "position", "=>", "decimal_at", "(", "text", ",", "trivia_end", "(", "text", ",", "state", ".", "position", ")", ")", ".", "after", ",", "capacity", "=>", "decimal_at", "(", "text", ",", "trivia_end", "(", "text", ",", "state", ".", "position", ")", ")", ".", "value", ")", ")", ")"]) := by decide +kernel

private theorem refinement_fact_13 :
  functionHeader "step" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "form", ":", "form_kind", ";", "token", ":", "token_kind", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "step", "'", "result", ")"]) := by decide +kernel

private theorem refinement_fact_14 :
  functionHeader "declaration_at" ";" Output.SourceShape.outputImplementation = some MainDispatch.declarationContract := by decide +kernel

private theorem refinement_fact_15 :
  functionHeader "argument_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "argument_at", "'", "result", ")"]) := by decide +kernel

private theorem refinement_fact_16 :
  functionHeader "value_at" ";" Output.SourceShape.outputImplementation = some (NativeText.Contracts.AtomHelper.specification .value) := by decide +kernel

private theorem refinement_fact_17 :
  functionHeader "expression_step" ";" Output.SourceShape.outputImplementation = some (NativeText.WorkerSource.stepSpecification) :=
    Eq.trans (by decide +kernel) NativeText.WorkerSource.step_declaration

private theorem refinement_fact_18 :
  functionHeader "target_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "same_target", ":", "boolean", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "target_at", "'", "result", ")"]) := by decide +kernel

private theorem refinement_fact_19 :
  functionHeader "dynamic_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "dynamic_at", "'", "result", ")"]) := by decide +kernel

private theorem refinement_fact_20 :
  functionHeader "assignment_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "assignment_at", "'", "result", ")"]) := by decide +kernel

private theorem refinement_fact_21 :
  functionHeader "output_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "output_at", "'", "result", ")"]) := by decide +kernel

private theorem refinement_fact_22 :
  functionHeader "declarations_at" ";" Output.SourceShape.outputImplementation = some MainDispatch.declarationsContract := by decide +kernel

private theorem refinement_fact_23 :
  functionHeader "lookup_from" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "first", ",", "after", ":", "cursor", ";", "index", ":", "positive", ")", "return", "binding_count", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "first", "<", "after", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "index", "<=", "names", ".", "count", "+", "1", ",", "post", "=>", "lookup_from", "'", "result", "<=", "names", ".", "count", ",", "subprogram_variant", "=>", "(", "increases", "=>", "index", ")"]) := by decide +kernel

private theorem refinement_fact_24 :
  functionHeader "expression_tail" ";" Output.SourceShape.outputImplementation = some (NativeText.WorkerSource.tailSpecification) := by decide +kernel

private theorem refinement_fact_26 :
  functionHeader "work_tail" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "remaining", ":", "concatenation_count", ")", "return", "boolean", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-", "position", ")"]) := by decide +kernel

private theorem refinement_fact_27 :
  functionHeader "within_work_budget" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ")", "return", "boolean", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", ",", "post", "=>", "(", "static", "=>", "within_work_budget", "'", "result", "=", "work_tail", "(", "text", ",", "1", ",", "max_concatenations", ")", ")"]) := by decide +kernel

private theorem refinement_fact_28 :
  functionHeader "comparison_at" ";" Output.SourceShape.outputImplementation = some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "comparison_at", "'", "result", ")"]) := by decide +kernel

private theorem refinement_fact_29 :
  functionHeader "fits" ";" Output.SourceShape.outputImplementation = some (["(", "value", ":", "expression_result", ";", "capacity", ":", "capacity_value", ")", "return", "boolean", "with", "global", "=>", "null"]) := by decide +kernel

private theorem refinement_string_declaration_at :
  functionHeader "string_declaration_at" ";" Output.SourceShape.outputImplementation = some (NativeTextObjects.signature ++ NativeTextObjects.aspects "string_declaration_at") := by decide +kernel

private theorem refinement_scalar_declaration_at :
  functionHeader "scalar_declaration_at" ";" Output.SourceShape.outputImplementation = some NativeInteger.declarationContract := by decide +kernel

private theorem refinement_scalar_constraint :
  functionHeader "scalar_constraint_at" ";" Output.SourceShape.outputImplementation = some
    (["(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ";", "base_bounds", ":", "scalars", ".", "interval", ":=", "scalars", ".", "full", ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata", ")", "return", "scalar_constraint_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", ",", "post", "=>", "scalar_constraint_at", "'", "result", ".", "after", "=", "0", "or", "else", "scalar_constraint_at", "'", "result", ".", "after", "in", "position", "..", "text", "'", "last", "+", "1"]) := by decide +kernel

private theorem refinement_image :
  functionHeader "image_at" ";" Output.SourceShape.outputImplementation = some (NativeText.Contracts.AtomHelper.specification .image) := by decide +kernel

private theorem refinement_subtype_fact_01 :
  functionHeader "lookup_subtype_model" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "index", ":", "subtype_count", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_subtypes", "(", "text", ",", "subtypes", ")", "and", "then", "index", "<=", "subtypes", ".", "count", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "qualifier_first", ",", "qualifier_after", ")", ",", "post", "=>", "lookup_subtype_model", "'", "result", "<=", "index", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "index", ")"]) := by decide +kernel

private theorem refinement_subtype_fact_02 :
  functionHeader "lookup_subtype_model" "is" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "index", ":", "subtype_count", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count"]) := by decide +kernel

private theorem refinement_subtype_fact_03 :
  functionHeader "lookup_subtype" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_subtypes", "(", "text", ",", "subtypes", ")", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_name_state", "(", "text", ",", "qualifier_first", ",", "qualifier_after", ")", ",", "post", "=>", "(", "runtime", "=>", "lookup_subtype", "'", "result", "<=", "subtypes", ".", "count", ",", "static", "=>", "lookup_subtype", "'", "result", "=", "lookup_subtype_model", "(", "text", ",", "subtypes", ",", "first", ",", "after", ",", "subtypes", ".", "count", ",", "qualifier_first", ",", "qualifier_after", ")", ")"]) := by decide +kernel

private theorem refinement_subtype_fact_04 :
  functionHeader "lookup_subtype" "is" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "subtypes", ":", "subtype_environment", ";", "first", ",", "after", ":", "literal_position", ";", "qualifier_first", ",", "qualifier_after", ":", "literal_position", ":=", "0", ")", "return", "subtype_count"]) := by decide +kernel

private theorem refinement_subtype_fact_05 :
  functionHeader "scalar_type_at" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "position", ":", "literal_position", ")", "return", "scalar_constraint_result", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "runtime", "=>", "scalar_type_at", "'", "result", ".", "after", "=", "0", "or", "else", "(", "scalar_type_at", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", "and", "then", "not", "scalars", ".", "is_empty", "(", "scalar_type_at", "'", "result", ".", "bounds", ")", ")", ",", "static", "=>", "(", "if", "scalar_type_at", "'", "result", ".", "after", "/=", "0", "then", "position", ">", "0", "and", "then", "skip_at", "(", "text", ",", "position", ")", "<", "scalar_type_at", "'", "result", ".", "after", ")", ")"]) := NativeTypeSpanSourceParts.scalar_type_header

private theorem refinement_subtype_fact_06 :
  functionHeader "scalar_type_at" "is" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "position", ":", "literal_position", ")", "return", "scalar_constraint_result"]) := by decide +kernel

private theorem refinement_subtype_fact_07 :
  functionHeader "subtype_declaration_at" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "arguments", ":", "boolean", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "subtype_declaration_at", "'", "result", ")", "and", "then", "(", "subtype_declaration_at", "'", "result", ".", "position", "=", "0", "or", "else", "subtype_declaration_at", "'", "result", ".", "position", ">", "state", ".", "position", ")"]) := by decide +kernel

private theorem refinement_subtype_fact_08 :
  functionHeader "subtype_declaration_at" "is" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ";", "arguments", ":", "boolean", ")", "return", "parser_state"]) := by decide +kernel

theorem candidate_refinement : RefinementFor Output.SourceShape.outputImplementation := by
  exact ⟨refinement_scalar_constraint, refinement_image, refinement_string_declaration_at, refinement_scalar_declaration_at, refinement_call_after, refinement_fact_05,
    refinement_fact_06,
    refinement_fact_07,
    refinement_fact_08,
    refinement_fact_09,
    refinement_fact_10,
    refinement_fact_11,
    refinement_fact_12,
    refinement_fact_13,
    refinement_fact_14,
    refinement_fact_15,
    refinement_fact_16,
    refinement_fact_17,
    refinement_fact_18,
    refinement_fact_19,
    refinement_fact_20,
    refinement_fact_21,
    refinement_fact_22,
    refinement_fact_23,
    refinement_fact_24,
    refinement_fact_26,
    refinement_fact_27,
    refinement_fact_28,
    refinement_fact_29,
    refinement_subtype_fact_01,
    refinement_subtype_fact_02,
    refinement_subtype_fact_03,
    refinement_subtype_fact_04,
    refinement_subtype_fact_05,
    refinement_subtype_fact_06,
    refinement_subtype_fact_07,
    refinement_subtype_fact_08⟩

/-- Functional adapter postconditions contain these exact interpreted trees.
This connects imperative lexical/loop adapters to their equations rather than
merely pinning a matching header string. -/
abbrev AdapterTranslationFor (bodyTokens : List String) : Prop :=
  functionHeader "skip_at" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "skip_at", "'", "result", "<=", "text", "'", "last", "+", "1", "and", "then", "(", "skip_at", "'", "result", "=", "("] ++
      Expressions.skipBody.render ++ [")", ")", ")"]) ∧
  functionHeader "name_after" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "(", "name_after", "'", "result", "=", "0", "or", "else", "name_after", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "name_after", "'", "result", "=", "("] ++
      Expressions.nameBody.render ++ [")", ")", ")"]) ∧
  functionHeader "lookup_name" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "first", ",", "after", ":", "literal_position", ")", "return", "binding_count", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "lookup_name", "'", "result", "<=", "names", ".", "count", "and", "then", "(", "lookup_name", "'", "result", "=", "("] ++
      Expressions.lookupBody.render ++ [")", ")", ")"]) ∧
  functionHeader "literal_at" ";" bodyTokens =
    some NativeText.LiteralSource.specification ∧
  functionHeader "expression_at" ";" bodyTokens =
    some (NativeText.WorkerSource.expressionSpecification) ∧
  functionHeader "capacity_at" ";" bodyTokens =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "(", "static", "=>", "valid_state", "(", "text", ",", "capacity_at", "'", "result", ")", "and", "then", "capacity_at", "'", "result", "=", "("] ++
      Expressions.capacityBody.render ++ [")", ")"]) ∧
  functionHeader "within_work_budget" ";" bodyTokens =
    some (["(", "text", ":", "string", ")", "return", "boolean", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", ",", "post", "=>", "(", "static", "=>", "within_work_budget", "'", "result", "="] ++
      Expressions.workBudgetBody.render ++ [")"])

private theorem adapter_fact_01 :
  functionHeader "skip_at" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "skip_at", "'", "result", "<=", "text", "'", "last", "+", "1", "and", "then", "(", "skip_at", "'", "result", "=", "("] ++
      Expressions.skipBody.render ++ [")", ")", ")"]) := by decide +kernel

private theorem adapter_fact_02 :
  functionHeader "name_after" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "position", ":", "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "(", "name_after", "'", "result", "=", "0", "or", "else", "name_after", "'", "result", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "name_after", "'", "result", "=", "("] ++
      Expressions.nameBody.render ++ [")", ")", ")"]) := by decide +kernel

private theorem adapter_fact_03 :
  functionHeader "lookup_name" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "first", ",", "after", ":", "literal_position", ")", "return", "binding_count", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then", "first", "<=", "text", "'", "last", "+", "1", "and", "then", "after", "<=", "text", "'", "last", "+", "1", ",", "post", "=>", "(", "static", "=>", "lookup_name", "'", "result", "<=", "names", ".", "count", "and", "then", "(", "lookup_name", "'", "result", "=", "("] ++
      Expressions.lookupBody.render ++ [")", ")", ")"]) := by decide +kernel

private theorem adapter_fact_04 :
  functionHeader "literal_at" ";" Output.SourceShape.outputImplementation =
    some NativeText.LiteralSource.specification := by decide +kernel

private theorem adapter_fact_05 :
  functionHeader "expression_at" ";" Output.SourceShape.outputImplementation =
    some (NativeText.WorkerSource.expressionSpecification) := ContextSourceParts.expression_header

private theorem adapter_fact_06 :
  functionHeader "capacity_at" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ";", "state", ":", "parser_state", ")", "return", "parser_state", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "state", ")", ",", "post", "=>", "(", "static", "=>", "valid_state", "(", "text", ",", "capacity_at", "'", "result", ")", "and", "then", "capacity_at", "'", "result", "=", "("] ++
      Expressions.capacityBody.render ++ [")", ")"]) := by decide +kernel

private theorem adapter_fact_07 :
  functionHeader "within_work_budget" ";" Output.SourceShape.outputImplementation =
    some (["(", "text", ":", "string", ")", "return", "boolean", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", ",", "post", "=>", "(", "static", "=>", "within_work_budget", "'", "result", "="] ++
      Expressions.workBudgetBody.render ++ [")"]) := by decide +kernel

theorem candidate_adapters : AdapterTranslationFor Output.SourceShape.outputImplementation := by
  exact ⟨adapter_fact_01,
    adapter_fact_02,
    adapter_fact_03,
    adapter_fact_04,
    adapter_fact_05,
    adapter_fact_06,
    adapter_fact_07⟩



end Silver.Compose.SourceBridge
