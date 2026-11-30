module

public import Silver.ComposeDeclarationExpectedTokens
public import Silver.ReviewedOutputShape
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section

/-! Focused kernel source check, reused by the complete source candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.SourceBridge.ContextSourceParts
open Silver.SourceBridge

theorem parser_state :
  Lexical.SourceBridge.recordDeclaration "parser_state" Output.SourceShape.outputImplementation = some (expectedTokens "record position : literal_position ; context_first : cursor := 1 ; package_first , package_after : literal_position := 0 ; functions : silver_function_bindings . metadata ; procedures : silver_procedure_bindings . metadata ; pure , assigned_in_functions : boolean ; hiding : hidden_marks ; first_parameter : silver_function_bindings . formal_count ; first_procedure_parameter : silver_procedure_bindings . formal_count ; names : binding_environment ; scalar_names : scalar_expressions . environment ; array_names : array_bindings . environment ; subtype_names : subtype_environment ; boolean_names : boolean_environment ; dynamic_first , dynamic_after : literal_position ; target : binding_count ; capacity : capacity_value ; end record") := by
  rw [DeclarationExpectedTokens.parserStateRecord]
  kernel_exact (Eq.refl (some ["record", "position", ":", "literal_position", ";", "context_first", ":", "cursor", ":=", "1", ";", "package_first", ",", "package_after", ":", "literal_position", ":=", "0", ";", "functions", ":", "silver_function_bindings", ".", "metadata", ";", "procedures", ":", "silver_procedure_bindings", ".", "metadata", ";", "pure", ",", "assigned_in_functions", ":", "boolean", ";", "hiding", ":", "hidden_marks", ";", "first_parameter", ":", "silver_function_bindings", ".", "formal_count", ";", "first_procedure_parameter", ":", "silver_procedure_bindings", ".", "formal_count", ";", "names", ":", "binding_environment", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ";", "array_names", ":", "array_bindings", ".", "environment", ";", "subtype_names", ":", "subtype_environment", ";", "boolean_names", ":", "boolean_environment", ";", "dynamic_first", ",", "dynamic_after", ":", "literal_position", ";", "target", ":", "binding_count", ";", "capacity", ":", "capacity_value", ";", "end", "record"]))

end Silver.Compose.SourceBridge.ContextSourceParts
