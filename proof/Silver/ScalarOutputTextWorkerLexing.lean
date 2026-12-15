module

public import Silver.SourceTokenNormalization

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization
open SourceBridge

/-! Checked lexical leaves for the text-worker rendering. Each equality reduces
only one existing source string. The composed worker proof reuses these facts
instead of retaining extraction, lexing and rendering reductions together. -/

theorem test_failed : expectedTokens "State.Position = 0" =
  [
    "state", ".", "position", "=", "0"] := by normalize_expected_tokens <;> decide +kernel

theorem test_complete : expectedTokens "State.Complete" =
  [
    "state", ".", "complete"] := by normalize_expected_tokens <;> decide +kernel

theorem test_needs : expectedTokens "State.Need_Operand" =
  [
    "state", ".", "need_operand"] := by normalize_expected_tokens <;> decide +kernel

theorem test_opened : expectedTokens "Open_After /= 0" =
  [
    "open_after", "/=", "0"] := by normalize_expected_tokens <;> decide +kernel

theorem test_badAtom : expectedTokens "Atom.After = 0 or else Atom.Operands > Max_Expression_Operands - State.Operands or else (Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen and then (Scalars.Is_Empty (Concatenated_First (State, Atom)) or else Scalars.Is_Empty (Concatenated_Last (State, Atom)))) or else Atom.Static_Length > Max_Source_Length - State.Static_Length or else Atom.Minimum_Length > Max_Source_Length - State.Minimum_Length" =
  [
    "atom", ".", "after", "=", "0", "or", "else", "atom", ".", "operands", ">", "max_expression_operands",
    "-", "state", ".", "operands", "or", "else", "(", "elaborating", "and", "then", "state", ".",
    "dynamic_count", "=", "0", "and", "then", "not", "atom", ".", "dynamic_seen", "and", "then", "(",
    "scalars", ".", "is_empty", "(", "concatenated_first", "(", "state", ",", "atom", ")", ")", "or",
    "else", "scalars", ".", "is_empty", "(", "concatenated_last", "(", "state", ",", "atom", ")", ")", ")",
    ")", "or", "else", "atom", ".", "static_length", ">", "max_source_length", "-", "state", ".",
    "static_length", "or", "else", "atom", ".", "minimum_length", ">", "max_source_length", "-", "state",
    ".", "minimum_length"] := by normalize_expected_tokens <;> decide +kernel

theorem test_joined : expectedTokens "Join_After /= 0" =
  [
    "join_after", "/=", "0"] := by normalize_expected_tokens <;> decide +kernel

theorem test_closed : expectedTokens "Close_After /= 0 and then State.Depth /= 0" =
  [
    "close_after", "/=", "0", "and", "then", "state", ".", "depth", "/=", "0"] := by normalize_expected_tokens <;> decide +kernel

theorem test_outermost : expectedTokens "State.Depth = 0" =
  [
    "state", ".", "depth", "=", "0"] := by normalize_expected_tokens <;> decide +kernel

theorem update_invalid : expectedTokens "Invalid_Expression_State" =
  [
    "invalid_expression_state"] := by normalize_expected_tokens <;> decide +kernel

theorem update_unchanged : expectedTokens "State" =
  [
    "state"] := by normalize_expected_tokens <;> decide +kernel

theorem update_opened : expectedTokens "(State with delta Position => Open_After, Depth => State.Depth + 1)" =
  [
    "(", "state", "with", "delta", "position", "=>", "open_after", ",", "depth", "=>", "state", ".",
    "depth", "+", "1", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem update_operand : expectedTokens "(State with delta Position => Atom.After, Minimum_Length => State.Minimum_Length + Atom.Minimum_Length, Static_Length => State.Static_Length + Atom.Static_Length, Dynamic_Count => State.Dynamic_Count + (if Atom.Dynamic_Seen then 1 else 0), Operands => State.Operands + Atom.Operands, Reads => Scalar_Expressions.Union_Reads (State.Reads, Atom.Reads), First_Index => (if Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen then Concatenated_First (State, Atom) else Scalars.Singleton (1)), Last_Index => (if Elaborating and then State.Dynamic_Count = 0 and then not Atom.Dynamic_Seen then Concatenated_Last (State, Atom) else Scalars.Singleton (0)), Named_Seen => State.Named_Seen or else Atom.Nonliteral_Seen, Empty_Value => State.Empty_Value or else Atom.Empty_Value, Need_Operand => False)" =
  [
    "(", "state", "with", "delta", "position", "=>", "atom", ".", "after", ",", "minimum_length", "=>",
    "state", ".", "minimum_length", "+", "atom", ".", "minimum_length", ",", "static_length", "=>",
    "state", ".", "static_length", "+", "atom", ".", "static_length", ",", "dynamic_count", "=>", "state",
    ".", "dynamic_count", "+", "(", "if", "atom", ".", "dynamic_seen", "then", "1", "else", "0", ")", ",",
    "operands", "=>", "state", ".", "operands", "+", "atom", ".", "operands", ",", "reads", "=>",
    "scalar_expressions", ".", "union_reads", "(", "state", ".", "reads", ",", "atom", ".", "reads", ")",
    ",", "first_index", "=>", "(", "if", "elaborating", "and", "then", "state", ".", "dynamic_count", "=",
    "0", "and", "then", "not", "atom", ".", "dynamic_seen", "then", "concatenated_first", "(", "state",
    ",", "atom", ")", "else", "scalars", ".", "singleton", "(", "1", ")", ")", ",", "last_index", "=>",
    "(", "if", "elaborating", "and", "then", "state", ".", "dynamic_count", "=", "0", "and", "then", "not",
    "atom", ".", "dynamic_seen", "then", "concatenated_last", "(", "state", ",", "atom", ")", "else",
    "scalars", ".", "singleton", "(", "0", ")", ")", ",", "named_seen", "=>", "state", ".", "named_seen",
    "or", "else", "atom", ".", "nonliteral_seen", ",", "empty_value", "=>", "state", ".", "empty_value",
    "or", "else", "atom", ".", "empty_value", ",", "need_operand", "=>", "false", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem update_join : expectedTokens "(State with delta Position => Join_After, Need_Operand => True)" =
  [
    "(", "state", "with", "delta", "position", "=>", "join_after", ",", "need_operand", "=>", "true", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem update_closed : expectedTokens "(State with delta Position => Close_After, Depth => State.Depth - 1)" =
  [
    "(", "state", "with", "delta", "position", "=>", "close_after", ",", "depth", "=>", "state", ".",
    "depth", "-", "1", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem update_complete : expectedTokens "(State with delta Complete => True)" =
  [
    "(", "state", "with", "delta", "complete", "=>", "true", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem worker_passed : expectedTokens "Scalar_Names, Integer_Hidden, Arrays, Initials, Elaborating, Context_First, Facts, Declaration_Count, Exec_Context => Exec_Context, Catalog => Catalog, Policy => Policy" =
  [
    "scalar_names", ",", "integer_hidden", ",", "arrays", ",", "initials", ",", "elaborating", ",",
    "context_first", ",", "facts", ",", "declaration_count", ",", "exec_context", "=>", "exec_context",
    ",", "catalog", "=>", "catalog", ",", "policy", "=>", "policy"] := by normalize_expected_tokens <;> decide +kernel

theorem worker_stepPrefix : expectedTokens "declare Open_After : constant Literal_Position := Take_Token (Text, State.Position, Left_Parenthesis); Atom : constant Value_Result := (if State.Position = 0 or else State.Complete or else not State.Need_Operand or else Open_After /= 0 then Invalid_Value else Value_At (Text, State.Position, Names," =
  [
    "declare", "open_after", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",",
    "state", ".", "position", ",", "left_parenthesis", ")", ";", "atom", ":", "constant", "value_result",
    ":=", "(", "if", "state", ".", "position", "=", "0", "or", "else", "state", ".", "complete", "or",
    "else", "not", "state", ".", "need_operand", "or", "else", "open_after", "/=", "0", "then",
    "invalid_value", "else", "value_at", "(", "text", ",", "state", ".", "position", ",", "names", ","] := by normalize_expected_tokens <;> decide +kernel

theorem worker_stepSuffix : expectedTokens ")); Join_After : constant Literal_Position := Take_Token (Text, State.Position, Ampersand); Close_After : constant Literal_Position := Take_Token (Text, State.Position, Right_Parenthesis); begin (" =
  [
    ")", ")", ";", "join_after", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",",
    "state", ".", "position", ",", "ampersand", ")", ";", "close_after", ":", "constant",
    "literal_position", ":=", "take_token", "(", "text", ",", "state", ".", "position", ",",
    "right_parenthesis", ")", ";", "begin", "("] := by normalize_expected_tokens <;> decide +kernel

theorem worker_formals : expectedTokens "(Text : String; Names : Binding_Environment; State : Expression_State; Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment; Integer_Hidden : Boolean := False; Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Elaborating : Boolean := False; Context_First : Cursor := 1; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count : Scalar_Expressions.Binding_Count := 0; Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return" =
  [
    "(", "text", ":", "string", ";", "names", ":", "binding_environment", ";", "state", ":",
    "expression_state", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=",
    "scalar_expressions", ".", "empty_environment", ";", "integer_hidden", ":", "boolean", ":=", "false",
    ";", "arrays", ":", "array_bindings", ".", "metadata", ":=", "array_bindings", ".", "empty_metadata",
    ";", "initials", ":", "array_bindings", ".", "element_array", ":=", "array_bindings", ".",
    "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";", "context_first", ":", "cursor",
    ":=", "1", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow", ";", "declaration_count", ":",
    "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=",
    "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":",
    "input_policy", ":=", "ordinary_input", ")", "return"] := by normalize_expected_tokens <;> decide +kernel

theorem contract_domain : expectedTokens "Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Context_First <= Text'Last + 1 and then Valid_Names (Text, Names) and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After) and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names) and then Array_Bindings.Valid_Metadata (Text, Arrays) and then Valid_Expression_State (Text, State), Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count) and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names))" =
  [
    "pre", "=>", "(", "runtime", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'",
    "length", "in", "1", "..", "max_source_length", "and", "then", "context_first", "<=", "text", "'",
    "last", "+", "1", "and", "then", "valid_names", "(", "text", ",", "names", ")", "and", "then",
    "valid_read_inputs", "(", "text", ",", "exec_context", ",", "facts", ",", "catalog", ")", "and",
    "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".", "first", ",", "policy", ".",
    "mask", ".", "after", ")", "and", "then", "scalar_expressions", ".", "valid_environment", "(", "text",
    ",", "scalar_names", ")", "and", "then", "array_bindings", ".", "valid_metadata", "(", "text", ",",
    "arrays", ")", "and", "then", "valid_expression_state", "(", "text", ",", "state", ")", ",", "static",
    "=>", "same_read_tables", "(", "exec_context", ",", "catalog", ",", "scalar_names", ",", "arrays", ",",
    "elaborating", ",", "declaration_count", ")", "and", "then", "(", "if", "catalog", ".", "role", "/=",
    "no_user_calls", "then", "names", "=", "exec_context", ".", "names", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem contract_stepResult : expectedTokens "Expression_State with Global => null," =
  [
    "expression_state", "with", "global", "=>", "null", ","] := by normalize_expected_tokens <;> decide +kernel

theorem contract_stepPost : expectedTokens ", Post => (Runtime => Valid_Expression_State (Text, Expression_Step'Result) and then (Expression_Step'Result.Position = 0 or else Expression_Step'Result.Complete or else Expression_Step'Result.Position > State.Position), Static => (if Valid_Read_Effect (Catalog, Policy.Watch, State.Reads) then Valid_Result_Reads (Catalog, Policy.Watch, Expression_Step'Result.Position, Expression_Step'Result.Reads))), Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position, Decreases => 25)" =
  [
    ",", "post", "=>", "(", "runtime", "=>", "valid_expression_state", "(", "text", ",", "expression_step",
    "'", "result", ")", "and", "then", "(", "expression_step", "'", "result", ".", "position", "=", "0",
    "or", "else", "expression_step", "'", "result", ".", "complete", "or", "else", "expression_step", "'",
    "result", ".", "position", ">", "state", ".", "position", ")", ",", "static", "=>", "(", "if",
    "valid_read_effect", "(", "catalog", ",", "policy", ".", "watch", ",", "state", ".", "reads", ")",
    "then", "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",", "expression_step", "'",
    "result", ".", "position", ",", "expression_step", "'", "result", ".", "reads", ")", ")", ")", ",",
    "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-",
    "state", ".", "position", ",", "decreases", "=>", "25", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem contract_tailResult : expectedTokens "Expression_Result with Ghost => Static, Global => null," =
  [
    "expression_result", "with", "ghost", "=>", "static", ",", "global", "=>", "null", ","] := by normalize_expected_tokens <;> decide +kernel

theorem contract_tailPostPrefix : expectedTokens ", Post => (Runtime => Expression_Tail'Result.After = 0 or else Expression_Tail'Result.After in State.Position .. Text'Last + 1, Static => (if State.Position = 0 then Expression_Tail'Result = Invalid_Expression elsif State.Complete then Expression_Tail'Result =" =
  [
    ",", "post", "=>", "(", "runtime", "=>", "expression_tail", "'", "result", ".", "after", "=", "0",
    "or", "else", "expression_tail", "'", "result", ".", "after", "in", "state", ".", "position", "..",
    "text", "'", "last", "+", "1", ",", "static", "=>", "(", "if", "state", ".", "position", "=", "0",
    "then", "expression_tail", "'", "result", "=", "invalid_expression", "elsif", "state", ".", "complete",
    "then", "expression_tail", "'", "result", "="] := by normalize_expected_tokens <;> decide +kernel

theorem contract_tailPostSuffix : expectedTokens ") and then (if Valid_Read_Effect (Catalog, Policy.Watch, State.Reads) then Valid_Result_Reads (Catalog, Policy.Watch, Expression_Tail'Result.After, Expression_Tail'Result.Reads))), Subprogram_Variant => (Decreases => (Text'Last + 1) - State.Position, Decreases => 26)" =
  [
    ")", "and", "then", "(", "if", "valid_read_effect", "(", "catalog", ",", "policy", ".", "watch", ",",
    "state", ".", "reads", ")", "then", "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch",
    ",", "expression_tail", "'", "result", ".", "after", ",", "expression_tail", "'", "result", ".",
    "reads", ")", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'",
    "last", "+", "1", ")", "-", "state", ".", "position", ",", "decreases", "=>", "26", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionHeader_0 : expectedTokens "(Text : String; Position : Literal_Position; Names : Binding_Environment; Scalar_Names : Scalar_Expressions.Environment := Scalar_Expressions.Empty_Environment;" =
  [
    "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "names", ":",
    "binding_environment", ";", "scalar_names", ":", "scalar_expressions", ".", "environment", ":=",
    "scalar_expressions", ".", "empty_environment", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionHeader_1 : expectedTokens "Integer_Hidden : Boolean := False; Arrays : Array_Bindings.Metadata := Array_Bindings.Empty_Metadata; Initials : Array_Bindings.Element_Array :=" =
  [
    "integer_hidden", ":", "boolean", ":=", "false", ";", "arrays", ":", "array_bindings", ".", "metadata",
    ":=", "array_bindings", ".", "empty_metadata", ";", "initials", ":", "array_bindings", ".",
    "element_array", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem expressionHeader_2 : expectedTokens "Array_Bindings.Empty_Values; Elaborating : Boolean := False; Context_First : Cursor := 1; Facts : Scalar_Flow := No_Scalar_Flow; Declaration_Count :" =
  [
    "array_bindings", ".", "empty_values", ";", "elaborating", ":", "boolean", ":=", "false", ";",
    "context_first", ":", "cursor", ":=", "1", ";", "facts", ":", "scalar_flow", ":=", "no_scalar_flow",
    ";", "declaration_count", ":"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionHeader_3 : expectedTokens "Scalar_Expressions.Binding_Count := 0; Exec_Context : Body_Context := No_Body_Context; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy :=" =
  [
    "scalar_expressions", ".", "binding_count", ":=", "0", ";", "exec_context", ":", "body_context", ":=",
    "no_body_context", ";", "catalog", ":", "function_catalog", ":=", "no_functions", ";", "policy", ":",
    "input_policy", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem expressionHeader_4 : expectedTokens "Ordinary_Input) return Value_Result" =
  [
    "ordinary_input", ")", "return", "value_result"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionDomain_0 : expectedTokens "with Global => null, Pre => (Runtime => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" =
  [
    "with", "global", "=>", "null", ",", "pre", "=>", "(", "runtime", "=>", "text", "'", "first", "=", "1",
    "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionDomain_1 : expectedTokens "and then Context_First <= Text'Last + 1" =
  [
    "and", "then", "context_first", "<=", "text", "'", "last", "+", "1"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionDomain_2 : expectedTokens "and then Position <= Text'Last + 1 and then Valid_Names (Text, Names) and then Valid_Read_Inputs (Text, Exec_Context, Facts, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After) and then Scalar_Expressions.Valid_Environment (Text, Scalar_Names) and then Array_Bindings.Valid_Metadata (Text, Arrays), Static => Same_Read_Tables (Exec_Context, Catalog, Scalar_Names, Arrays, Elaborating, Declaration_Count) and then (if Catalog.Role /= No_User_Calls then Names = Exec_Context.Names)), Post => (Runtime =>" =
  [
    "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "valid_names", "(",
    "text", ",", "names", ")", "and", "then", "valid_read_inputs", "(", "text", ",", "exec_context", ",",
    "facts", ",", "catalog", ")", "and", "then", "valid_name_state", "(", "text", ",", "policy", ".",
    "mask", ".", "first", ",", "policy", ".", "mask", ".", "after", ")", "and", "then",
    "scalar_expressions", ".", "valid_environment", "(", "text", ",", "scalar_names", ")", "and", "then",
    "array_bindings", ".", "valid_metadata", "(", "text", ",", "arrays", ")", ",", "static", "=>",
    "same_read_tables", "(", "exec_context", ",", "catalog", ",", "scalar_names", ",", "arrays", ",",
    "elaborating", ",", "declaration_count", ")", "and", "then", "(", "if", "catalog", ".", "role", "/=",
    "no_user_calls", "then", "names", "=", "exec_context", ".", "names", ")", ")", ",", "post", "=>", "(",
    "runtime", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionSeed_0 : expectedTokens "(Position => Position, Minimum_Length => 0, Static_Length => 0, Dynamic_Count => 0, Operands => 0, Depth => 0, Named_Seen => False, Need_Operand => True, Complete => False, Empty_Value => False, Reads => Scalar_Expressions.No_Reads, First_Index => Scalars.Singleton (1), Last_Index => Scalars.Singleton (0))" =
  [
    "(", "position", "=>", "position", ",", "minimum_length", "=>", "0", ",", "static_length", "=>", "0",
    ",", "dynamic_count", "=>", "0", ",", "operands", "=>", "0", ",", "depth", "=>", "0", ",",
    "named_seen", "=>", "false", ",", "need_operand", "=>", "true", ",", "complete", "=>", "false", ",",
    "empty_value", "=>", "false", ",", "reads", "=>", "scalar_expressions", ".", "no_reads", ",",
    "first_index", "=>", "scalars", ".", "singleton", "(", "1", ")", ",", "last_index", "=>", "scalars",
    ".", "singleton", "(", "0", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem expressionPost_0 : expectedTokens "Post => (Static => (Expression_At'Result.After = 0 or else Expression_At'Result.After in Position + 1 .. Text'Last + 1) and then (Expression_At'Result = Expression_Tail (Text, Names," =
  [
    "post", "=>", "(", "static", "=>", "(", "expression_at", "'", "result", ".", "after", "=", "0", "or",
    "else", "expression_at", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text", "'",
    "last", "+", "1", ")", "and", "then", "(", "expression_at", "'", "result", "=", "expression_tail", "(",
    "text", ",", "names", ","] := by normalize_expected_tokens <;> decide +kernel

theorem expressionPost_1 : expectedTokens ")) and then Valid_Result_Reads (Catalog, Policy.Watch, Expression_At'Result.After, Expression_At'Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 27)" =
  [
    ")", ")", "and", "then", "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",",
    "expression_at", "'", "result", ".", "after", ",", "expression_at", "'", "result", ".", "reads", ")",
    ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")",
    "-", "position", ",", "decreases", "=>", "27", ")"] := by normalize_expected_tokens <;> decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText.WorkerSource.Normalization
