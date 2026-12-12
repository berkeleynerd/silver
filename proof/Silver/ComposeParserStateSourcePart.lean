module

public import Silver.ComposeAtomAdmission
public import Silver.ComposeDeclarationExpectedTokens
public import Silver.NamesSourceShape
public import Silver.ReviewedOutputShape
public import Silver.SourceDeclarations
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section

/-! Focused kernel source check, reused by the complete source candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.SourceBridge.ContextSourceParts
open Silver.SourceBridge

/-- The context clauses and opening declarations select the library package
whose operation-set type implements subtype visibility. -/
def namesRenamingPrefix : List String :=
  ["silver_profile", "silver_output_lexical", "silver_path_facts", "silver_integer_literals",
   "silver_names", "silver_scalars", "silver_scalar_literals", "silver_scalar_expressions",
   "silver_array_bindings", "silver_integer_image", "silver_length_intervals",
   "silver_function_bindings", "silver_procedure_bindings"].flatMap (fun unit => ["with", unit, ";"]) ++
    expectedTokens "package body Silver_Output_Profile with SPARK_Mode => On is" ++
    expectedTokens "use Silver_Profile; use Silver_Output_Lexical; package Names renames Silver_Names;"

/-- The parser binds its subtype to the packed table declared in the
corresponding Silver_Names specification. -/
structure SubtypeVisibilityFor (bodyTokens namesSpecTokens : List String) : Prop where
  namesPackage : bodyTokens.take namesRenamingPrefix.length = namesRenamingPrefix
  declaration : Lexical.SourceBridge.subtypeDeclaration "subtype_visibility" bodyTokens =
    some (expectedTokens "Names.Operation_Set")
  representation : typeDeclaration "operation_set" namesSpecTokens =
    some (expectedTokens "array (Operation_Kind) of Boolean with Pack")

theorem subtype_visibility :
    SubtypeVisibilityFor Output.SourceShape.outputImplementation Names.SourceShape.spec where
  namesPackage := by decide +kernel
  declaration := by decide +kernel
  representation := by decide +kernel

theorem parser_state :
  Lexical.SourceBridge.recordDeclaration "parser_state" Output.SourceShape.outputImplementation = some (expectedTokens "record position : literal_position ; context_first : cursor := 1 ; package_first , package_after : literal_position := 0 ; functions : silver_function_bindings . metadata ; procedures : silver_procedure_bindings . metadata ; pure , assigned_in_functions : boolean ; direct_uses : names . operation_set := names . no_operations ; direct_callees : packages . routine_set := packages . empty_routine_set ; hiding : hidden_marks ; first_parameter : silver_function_bindings . formal_count ; first_procedure_parameter : silver_procedure_bindings . formal_count ; names : binding_environment ; scalar_names : scalar_expressions . environment ; array_names : array_bindings . environment ; subtype_names : subtype_environment ; boolean_names : boolean_environment ; dynamic_first , dynamic_after : literal_position ; target : binding_count ; capacity : capacity_value ; end record") := by
  rw [DeclarationExpectedTokens.parserStateRecord]
  kernel_exact (Eq.refl (some ["record", "position", ":", "literal_position", ";", "context_first", ":", "cursor", ":=", "1", ";", "package_first", ",", "package_after", ":", "literal_position", ":=", "0", ";", "functions", ":", "silver_function_bindings", ".", "metadata", ";", "procedures", ":", "silver_procedure_bindings", ".", "metadata", ";", "pure", ",", "assigned_in_functions", ":", "boolean", ";", "direct_uses", ":", "names", ".", "operation_set", ":=", "names", ".", "no_operations", ";", "direct_callees", ":", "packages", ".", "routine_set", ":=", "packages", ".", "empty_routine_set", ";", "hiding", ":", "hidden_marks", ";", "first_parameter", ":", "silver_function_bindings", ".", "formal_count", ";", "first_procedure_parameter", ":", "silver_procedure_bindings", ".", "formal_count", ";", "names", ":", "binding_environment", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ";", "array_names", ":", "array_bindings", ".", "environment", ";", "subtype_names", ":", "subtype_environment", ";", "boolean_names", ":", "boolean_environment", ";", "dynamic_first", ",", "dynamic_after", ":", "literal_position", ";", "target", ":", "binding_count", ";", "capacity", ":", "capacity_value", ";", "end", "record"]))

theorem initial_state :
  Source.declaration "initial_state" Output.SourceShape.outputImplementation = some (expectedTokens "constant parser_state := ( position => 1 , context_first => 1 , package_first => 0 , package_after => 0 , functions => functions . empty_metadata , procedures => procedures . empty_metadata , pure => false , assigned_in_functions => false , direct_uses => names . no_operations , direct_callees => packages . empty_routine_set , hiding => no_hidden_marks , first_parameter => 0 , first_procedure_parameter => 0 , names => empty_environment , scalar_names => scalar_expressions . empty_environment , array_names => array_bindings . empty_environment , subtype_names => empty_subtypes , boolean_names => empty_booleans , dynamic_first => 0 , dynamic_after => 0 , target => 0 , capacity => max_source_length )") := by
  rw [DeclarationExpectedTokens.initialStateDeclaration]
  kernel_exact (Eq.refl (some ["constant", "parser_state", ":=", "(", "position", "=>", "1", ",", "context_first", "=>", "1", ",", "package_first", "=>", "0", ",", "package_after", "=>", "0", ",", "functions", "=>", "functions", ".", "empty_metadata", ",", "procedures", "=>", "procedures", ".", "empty_metadata", ",", "pure", "=>", "false", ",", "assigned_in_functions", "=>", "false", ",", "direct_uses", "=>", "names", ".", "no_operations", ",", "direct_callees", "=>", "packages", ".", "empty_routine_set", ",", "hiding", "=>", "no_hidden_marks", ",", "first_parameter", "=>", "0", ",", "first_procedure_parameter", "=>", "0", ",", "names", "=>", "empty_environment", ",", "scalar_names", "=>", "scalar_expressions", ".", "empty_environment", ",", "array_names", "=>", "array_bindings", ".", "empty_environment", ",", "subtype_names", "=>", "empty_subtypes", ",", "boolean_names", "=>", "empty_booleans", ",", "dynamic_first", "=>", "0", ",", "dynamic_after", "=>", "0", ",", "target", "=>", "0", ",", "capacity", "=>", "max_source_length", ")"]))

theorem invalid_state :
  Source.declaration "invalid_state" Output.SourceShape.outputImplementation = some (expectedTokens "constant parser_state := ( position => 0 , context_first => 1 , package_first => 0 , package_after => 0 , functions => functions . empty_metadata , procedures => procedures . empty_metadata , pure => false , assigned_in_functions => false , direct_uses => names . no_operations , direct_callees => packages . empty_routine_set , hiding => no_hidden_marks , first_parameter => 0 , first_procedure_parameter => 0 , names => empty_environment , scalar_names => scalar_expressions . empty_environment , array_names => array_bindings . empty_environment , subtype_names => empty_subtypes , boolean_names => empty_booleans , dynamic_first => 0 , dynamic_after => 0 , target => 0 , capacity => 0 )") := by
  rw [DeclarationExpectedTokens.invalidStateDeclaration]
  kernel_exact (Eq.refl (some ["constant", "parser_state", ":=", "(", "position", "=>", "0", ",", "context_first", "=>", "1", ",", "package_first", "=>", "0", ",", "package_after", "=>", "0", ",", "functions", "=>", "functions", ".", "empty_metadata", ",", "procedures", "=>", "procedures", ".", "empty_metadata", ",", "pure", "=>", "false", ",", "assigned_in_functions", "=>", "false", ",", "direct_uses", "=>", "names", ".", "no_operations", ",", "direct_callees", "=>", "packages", ".", "empty_routine_set", ",", "hiding", "=>", "no_hidden_marks", ",", "first_parameter", "=>", "0", ",", "first_procedure_parameter", "=>", "0", ",", "names", "=>", "empty_environment", ",", "scalar_names", "=>", "scalar_expressions", ".", "empty_environment", ",", "array_names", "=>", "array_bindings", ".", "empty_environment", ",", "subtype_names", "=>", "empty_subtypes", ",", "boolean_names", "=>", "empty_booleans", ",", "dynamic_first", "=>", "0", ",", "dynamic_after", "=>", "0", ",", "target", "=>", "0", ",", "capacity", "=>", "0", ")"]))

theorem parser_direct_use_defaults (op : Names.Operation) :
    initialState.directUses.get op = false ∧ invalidState.directUses.get op = false := by
  cases op <;> exact ⟨rfl, rfl⟩

theorem parser_direct_callee_defaults :
    initialState.directCallees = PackageBindings.emptyRoutineSet ∧
    invalidState.directCallees = PackageBindings.emptyRoutineSet := ⟨rfl, rfl⟩

end Silver.Compose.SourceBridge.ContextSourceParts
