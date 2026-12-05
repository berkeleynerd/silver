module

public import Silver.ComposeAtomAdmission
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
  Lexical.SourceBridge.recordDeclaration "parser_state" Output.SourceShape.outputImplementation = some (expectedTokens "record position : literal_position ; context_first : cursor := 1 ; package_first , package_after : literal_position := 0 ; functions : silver_function_bindings . metadata ; procedures : silver_procedure_bindings . metadata ; pure , assigned_in_functions : boolean ; direct_uses : names . operation_set := names . no_operations ; hiding : hidden_marks ; first_parameter : silver_function_bindings . formal_count ; first_procedure_parameter : silver_procedure_bindings . formal_count ; names : binding_environment ; scalar_names : scalar_expressions . environment ; array_names : array_bindings . environment ; subtype_names : subtype_environment ; boolean_names : boolean_environment ; dynamic_first , dynamic_after : literal_position ; target : binding_count ; capacity : capacity_value ; end record") := by
  rw [DeclarationExpectedTokens.parserStateRecord]
  kernel_exact (Eq.refl (some ["record", "position", ":", "literal_position", ";", "context_first", ":", "cursor", ":=", "1", ";", "package_first", ",", "package_after", ":", "literal_position", ":=", "0", ";", "functions", ":", "silver_function_bindings", ".", "metadata", ";", "procedures", ":", "silver_procedure_bindings", ".", "metadata", ";", "pure", ",", "assigned_in_functions", ":", "boolean", ";", "direct_uses", ":", "names", ".", "operation_set", ":=", "names", ".", "no_operations", ";", "hiding", ":", "hidden_marks", ";", "first_parameter", ":", "silver_function_bindings", ".", "formal_count", ";", "first_procedure_parameter", ":", "silver_procedure_bindings", ".", "formal_count", ";", "names", ":", "binding_environment", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ";", "array_names", ":", "array_bindings", ".", "environment", ";", "subtype_names", ":", "subtype_environment", ";", "boolean_names", ":", "boolean_environment", ";", "dynamic_first", ",", "dynamic_after", ":", "literal_position", ";", "target", ":", "binding_count", ";", "capacity", ":", "capacity_value", ";", "end", "record"]))

theorem initial_state :
  Source.declaration "initial_state" Output.SourceShape.outputImplementation = some (expectedTokens "constant parser_state := ( position => 1 , context_first => 1 , package_first => 0 , package_after => 0 , functions => functions . empty_metadata , procedures => procedures . empty_metadata , pure => false , assigned_in_functions => false , direct_uses => names . no_operations , hiding => no_hidden_marks , first_parameter => 0 , first_procedure_parameter => 0 , names => empty_environment , scalar_names => scalar_expressions . empty_environment , array_names => array_bindings . empty_environment , subtype_names => empty_subtypes , boolean_names => empty_booleans , dynamic_first => 0 , dynamic_after => 0 , target => 0 , capacity => max_source_length )") := by decide +kernel

theorem invalid_state :
  Source.declaration "invalid_state" Output.SourceShape.outputImplementation = some (expectedTokens "constant parser_state := ( position => 0 , context_first => 1 , package_first => 0 , package_after => 0 , functions => functions . empty_metadata , procedures => procedures . empty_metadata , pure => false , assigned_in_functions => false , direct_uses => names . no_operations , hiding => no_hidden_marks , first_parameter => 0 , first_procedure_parameter => 0 , names => empty_environment , scalar_names => scalar_expressions . empty_environment , array_names => array_bindings . empty_environment , subtype_names => empty_subtypes , boolean_names => empty_booleans , dynamic_first => 0 , dynamic_after => 0 , target => 0 , capacity => 0 )") := by decide +kernel

theorem parser_direct_use_defaults (op : Names.Operation) :
    initialState.directUses.get op = false ∧ invalidState.directUses.get op = false := by
  cases op <;> exact ⟨rfl, rfl⟩

end Silver.Compose.SourceBridge.ContextSourceParts
