module

public import Silver.SourceTokenNormalization

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Normalization
open SourceBridge

/-! Kernel-checked lexical leaves from the unchanged lower condition renderers. -/

theorem leaf_0 : expectedTokens "Character_At (Text," =
  [
    "character_at", "(", "text", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_1 : expectedTokens ", Context.Names, Context.Scalar_Names, Context.Array_Names, Initials, Context.Elaborating, Facts, Context.Declaration_Count, Exec_Context => Context, Catalog => Catalog, Policy => Policy)" =
  [
    ",", "context", ".", "names", ",", "context", ".", "scalar_names", ",", "context", ".",
    "array_names", ",", "initials", ",", "context", ".", "elaborating", ",", "facts", ",", "context",
    ".", "declaration_count", ",", "exec_context", "=>", "context", ",", "catalog", "=>", "catalog",
    ",", "policy", "=>", "policy", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_2 : expectedTokens "declare Left : constant Value_Result :=" =
  [
    "declare", "left", ":", "constant", "value_result", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_3 : expectedTokens "; Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After); Right : constant Value_Result := (if Operator.After = 0 then Invalid_Value else" =
  [
    ";", "operator", ":", "constant", "comparison_result", ":=", "scalar_comparison_at", "(", "text",
    ",", "left", ".", "after", ")", ";", "right", ":", "constant", "value_result", ":=", "(", "if",
    "operator", ".", "after", "=", "0", "then", "invalid_value", "else"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_4 : expectedTokens "); begin (if Left.After = 0 or else Operator.After = 0 or else Right.After <= Position or else not (Left.Nonliteral_Seen or else Right.Nonliteral_Seen) then (Count => Facts.Count, After => 0, Reads => Scalar_Expressions.No_Reads, When_True => (Facts with delta Path => Paths.Empty_Context), When_False => (Facts with delta Path => Paths.Empty_Context)) else (Count => Facts.Count, After => Right.After, Reads =>" =
  [
    ")", ";", "begin", "(", "if", "left", ".", "after", "=", "0", "or", "else", "operator", ".",
    "after", "=", "0", "or", "else", "right", ".", "after", "<=", "position", "or", "else", "not",
    "(", "left", ".", "nonliteral_seen", "or", "else", "right", ".", "nonliteral_seen", ")", "then",
    "(", "count", "=>", "facts", ".", "count", ",", "after", "=>", "0", ",", "reads", "=>",
    "scalar_expressions", ".", "no_reads", ",", "when_true", "=>", "(", "facts", "with", "delta",
    "path", "=>", "paths", ".", "empty_context", ")", ",", "when_false", "=>", "(", "facts", "with",
    "delta", "path", "=>", "paths", ".", "empty_context", ")", ")", "else", "(", "count", "=>",
    "facts", ".", "count", ",", "after", "=>", "right", ".", "after", ",", "reads", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_5 : expectedTokens ", When_True => Facts, When_False => Facts))" =
  [
    ",", "when_true", "=>", "facts", ",", "when_false", "=>", "facts", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_6 : expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input) return Condition_Result" =
  [
    "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
    "literal_position", ";", "facts", ":", "scalar_flow", ";", "initials", ":", "array_bindings",
    ".", "element_array", ":=", "array_bindings", ".", "empty_values", ";", "catalog", ":",
    "function_catalog", ":=", "no_functions", ";", "policy", ":", "input_policy", ":=",
    "ordinary_input", ")", "return", "condition_result"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_7 : expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After) and then Valid_Flow (Context, Facts) and then Position <= Text'Last + 1, Post => (Runtime => Valid_Condition (Context, Character_Condition'Result) and then (Character_Condition'Result.After = 0 or else Character_Condition'Result.After in Position + 1 .. Text'Last + 1), Static => Valid_Result_Reads (Catalog, Policy.Watch, Character_Condition'Result.After, Character_Condition'Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 24)" =
  [
    "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then",
    "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_context", "(",
    "text", ",", "context", ")", "and", "then", "valid_function_catalog", "(", "text", ",",
    "catalog", ")", "and", "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".",
    "first", ",", "policy", ".", "mask", ".", "after", ")", "and", "then", "valid_flow", "(",
    "context", ",", "facts", ")", "and", "then", "position", "<=", "text", "'", "last", "+", "1",
    ",", "post", "=>", "(", "runtime", "=>", "valid_condition", "(", "context", ",",
    "character_condition", "'", "result", ")", "and", "then", "(", "character_condition", "'",
    "result", ".", "after", "=", "0", "or", "else", "character_condition", "'", "result", ".",
    "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", ",", "static",
    "=>", "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",",
    "character_condition", "'", "result", ".", "after", ",", "character_condition", "'", "result",
    ".", "reads", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>", "(", "text",
    "'", "last", "+", "1", ")", "-", "position", ",", "decreases", "=>", "24", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_8 : expectedTokens "Name : constant Scalar_Expressions.Name_Reference := Scalar_Expressions.Read_Reference (Text, Position); Head : constant Packages.Name_Span := (if Name.Qualifier_First = 0 then (Name.First, Name.After) else (Name.Qualifier_First, Name.Qualifier_After)); Flag : Boolean_Count; Target : Array_Bindings.Binding_Count; begin if Name.After = 0 or else Packages.Same_Name (Text, Head, Policy.Mask) or else Packages.Same_Name (Text, Head, (Context.Mask_First, Context.Mask_After)) then return Invalid_Input; end if;" =
  [
    "name", ":", "constant", "scalar_expressions", ".", "name_reference", ":=", "scalar_expressions",
    ".", "read_reference", "(", "text", ",", "position", ")", ";", "head", ":", "constant",
    "packages", ".", "name_span", ":=", "(", "if", "name", ".", "qualifier_first", "=", "0", "then",
    "(", "name", ".", "first", ",", "name", ".", "after", ")", "else", "(", "name", ".",
    "qualifier_first", ",", "name", ".", "qualifier_after", ")", ")", ";", "flag", ":",
    "boolean_count", ";", "target", ":", "array_bindings", ".", "binding_count", ";", "begin", "if",
    "name", ".", "after", "=", "0", "or", "else", "packages", ".", "same_name", "(", "text", ",",
    "head", ",", "policy", ".", "mask", ")", "or", "else", "packages", ".", "same_name", "(", "text",
    ",", "head", ",", "(", "context", ".", "mask_first", ",", "context", ".", "mask_after", ")", ")",
    "then", "return", "invalid_input", ";", "end", "if", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_9 : expectedTokens "if Boolean_Atom_After (Text, Context, Position) /= 0 then Flag := Lookup_Boolean (Text, Context.Boolean_Names, Name.First, Name.After, Name.Qualifier_First, Name.Qualifier_After); if Flag = 0 then return (Name.After, Scalar_Expressions.No_Reads); end if; return (Name.After, Binding_Read (Catalog, Policy.Watch, (Context.Boolean_Names.Items (Flag).First, Context.Boolean_Names.Items (Flag).After), Functions.Boolean_Kind, Name.Qualifier_First /= 0)); elsif Name.Qualifier_First = 0 then Target := Array_Bindings.Lookup (Text, Context.Array_Names, Name.First, Name.After); if Target /= 0 then return Boolean_Component (Text, Context, Position, Name, Target, Facts, Catalog, Policy, Initials); end if; end if;" =
  [
    "if", "boolean_atom_after", "(", "text", ",", "context", ",", "position", ")", "/=", "0", "then",
    "flag", ":=", "lookup_boolean", "(", "text", ",", "context", ".", "boolean_names", ",", "name",
    ".", "first", ",", "name", ".", "after", ",", "name", ".", "qualifier_first", ",", "name", ".",
    "qualifier_after", ")", ";", "if", "flag", "=", "0", "then", "return", "(", "name", ".", "after",
    ",", "scalar_expressions", ".", "no_reads", ")", ";", "end", "if", ";", "return", "(", "name",
    ".", "after", ",", "binding_read", "(", "catalog", ",", "policy", ".", "watch", ",", "(",
    "context", ".", "boolean_names", ".", "items", "(", "flag", ")", ".", "first", ",", "context",
    ".", "boolean_names", ".", "items", "(", "flag", ")", ".", "after", ")", ",", "functions", ".",
    "boolean_kind", ",", "name", ".", "qualifier_first", "/=", "0", ")", ")", ";", "elsif", "name",
    ".", "qualifier_first", "=", "0", "then", "target", ":=", "array_bindings", ".", "lookup", "(",
    "text", ",", "context", ".", "array_names", ",", "name", ".", "first", ",", "name", ".", "after",
    ")", ";", "if", "target", "/=", "0", "then", "return", "boolean_component", "(", "text", ",",
    "context", ",", "position", ",", "name", ",", "target", ",", "facts", ",", "catalog", ",",
    "policy", ",", "initials", ")", ";", "end", "if", ";", "end", "if", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_10 : expectedTokens "if Catalog.Role = No_User_Calls then return Invalid_Input; end if; declare Value : constant Scalar_Expressions.Expression_Result := Read_User_Call (Text, Context, Position, Facts, Catalog, Functions.Boolean_Kind, Policy, Initials); begin return (if Value.After = 0 then Invalid_Input else (Value.After, Value.Reads)); end; end Read_Boolean_Leaf;" =
  [
    "if", "catalog", ".", "role", "=", "no_user_calls", "then", "return", "invalid_input", ";",
    "end", "if", ";", "declare", "value", ":", "constant", "scalar_expressions", ".",
    "expression_result", ":=", "read_user_call", "(", "text", ",", "context", ",", "position", ",",
    "facts", ",", "catalog", ",", "functions", ".", "boolean_kind", ",", "policy", ",", "initials",
    ")", ";", "begin", "return", "(", "if", "value", ".", "after", "=", "0", "then", "invalid_input",
    "else", "(", "value", ".", "after", ",", "value", ".", "reads", ")", ")", ";", "end", ";", "end",
    "read_boolean_leaf", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_11 : expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Policy : Input_Policy; Initials : Array_Bindings.Element_Array) return Input_Result" =
  [
    "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
    "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog",
    ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array",
    ")", "return", "input_result"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_12 : expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Flow (Context, Facts) and then Valid_Function_Catalog (Text, Catalog) and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After), Post => (Runtime => (if Read_Boolean_Leaf'Result.After = 0 then Read_Boolean_Leaf'Result = Invalid_Input else Read_Boolean_Leaf'Result.After in Position + 1 .. Text'Last + 1), Static => Valid_Result_Reads (Catalog, Policy.Watch, Read_Boolean_Leaf'Result.After, Read_Boolean_Leaf'Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases => 14)" =
  [
    "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then",
    "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=",
    "text", "'", "last", "+", "1", "and", "then", "valid_context", "(", "text", ",", "context", ")",
    "and", "then", "valid_flow", "(", "context", ",", "facts", ")", "and", "then",
    "valid_function_catalog", "(", "text", ",", "catalog", ")", "and", "then", "valid_name_state",
    "(", "text", ",", "policy", ".", "mask", ".", "first", ",", "policy", ".", "mask", ".", "after",
    ")", ",", "post", "=>", "(", "runtime", "=>", "(", "if", "read_boolean_leaf", "'", "result", ".",
    "after", "=", "0", "then", "read_boolean_leaf", "'", "result", "=", "invalid_input", "else",
    "read_boolean_leaf", "'", "result", ".", "after", "in", "position", "+", "1", "..", "text", "'",
    "last", "+", "1", ")", ",", "static", "=>", "valid_result_reads", "(", "catalog", ",", "policy",
    ".", "watch", ",", "read_boolean_leaf", "'", "result", ".", "after", ",", "read_boolean_leaf",
    "'", "result", ".", "reads", ")", ")", ",", "subprogram_variant", "=>", "(", "decreases", "=>",
    "(", "text", "'", "last", "+", "1", ")", "-", "position", ",", "decreases", "=>", "14", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_13 : expectedTokens "Scalar_Expressions.Union_Reads (" =
  [
    "scalar_expressions", ".", "union_reads", "("] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_14 : expectedTokens ".Reads," =
  [
    ".", "reads", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_15 : expectedTokens ".Reads)" =
  [
    ".", "reads", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_16 : expectedTokens "(Text, Context," =
  [
    "(", "text", ",", "context", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_17 : expectedTokens ", Facts," =
  [
    ",", "facts", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_18 : expectedTokens "Initials, Catalog => Catalog, Policy => Policy)" =
  [
    "initials", ",", "catalog", "=>", "catalog", ",", "policy", "=>", "policy", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_19 : expectedTokens "(Facts with delta Path => Paths.Assume_Valid (Facts.Path))" =
  [
    "(", "facts", "with", "delta", "path", "=>", "paths", ".", "assume_valid", "(", "facts", ".",
    "path", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_20 : expectedTokens "(Facts with delta Path => Paths.Assume_Invalid (Facts.Path))" =
  [
    "(", "facts", "with", "delta", "path", "=>", "paths", ".", "assume_invalid", "(", "facts", ".",
    "path", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_21 : expectedTokens "if Position = 0 then Invalid_Condition (Facts) else (declare After : constant Literal_Position := Take_Token (Text, Position, Left_Parenthesis); Atom : constant Input_Result := (if After /= 0 then Invalid_Input else Read_Boolean_Leaf (Text, Context, Position, Facts, Catalog, Policy, Initials)); begin (if After /= 0 then (declare Result : constant Condition_Result (Facts.Count) :=" =
  [
    "if", "position", "=", "0", "then", "invalid_condition", "(", "facts", ")", "else", "(",
    "declare", "after", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",",
    "position", ",", "left_parenthesis", ")", ";", "atom", ":", "constant", "input_result", ":=",
    "(", "if", "after", "/=", "0", "then", "invalid_input", "else", "read_boolean_leaf", "(", "text",
    ",", "context", ",", "position", ",", "facts", ",", "catalog", ",", "policy", ",", "initials",
    ")", ")", ";", "begin", "(", "if", "after", "/=", "0", "then", "(", "declare", "result", ":",
    "constant", "condition_result", "(", "facts", ".", "count", ")", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_22 : expectedTokens "; Close : constant Literal_Position := Take_Token (Text, Result.After, Right_Parenthesis); begin (if Close = 0 then Invalid_Condition (Facts) else (Result with delta After => Close))) elsif Atom.After /= 0 then (Facts.Count, Atom.After, Facts, Facts, Atom.Reads) elsif Context.Dynamic_First = 0 and then not Context.Procedure_Effects then Invalid_Condition (Facts) else (declare After_Call : constant Literal_Position := Call_After (Text, Context, Position, Names.Validity_Call, Policy.Mask); begin (if After_Call = 0 then Invalid_Condition (Facts) else (Count => Facts.Count, After => After_Call, Reads => Scalar_Expressions.Validity_Read, When_True =>" =
  [
    ";", "close", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",",
    "result", ".", "after", ",", "right_parenthesis", ")", ";", "begin", "(", "if", "close", "=",
    "0", "then", "invalid_condition", "(", "facts", ")", "else", "(", "result", "with", "delta",
    "after", "=>", "close", ")", ")", ")", "elsif", "atom", ".", "after", "/=", "0", "then", "(",
    "facts", ".", "count", ",", "atom", ".", "after", ",", "facts", ",", "facts", ",", "atom", ".",
    "reads", ")", "elsif", "context", ".", "dynamic_first", "=", "0", "and", "then", "not",
    "context", ".", "procedure_effects", "then", "invalid_condition", "(", "facts", ")", "else", "(",
    "declare", "after_call", ":", "constant", "literal_position", ":=", "call_after", "(", "text",
    ",", "context", ",", "position", ",", "names", ".", "validity_call", ",", "policy", ".", "mask",
    ")", ";", "begin", "(", "if", "after_call", "=", "0", "then", "invalid_condition", "(", "facts",
    ")", "else", "(", "count", "=>", "facts", ".", "count", ",", "after", "=>", "after_call", ",",
    "reads", "=>", "scalar_expressions", ".", "validity_read", ",", "when_true", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_23 : expectedTokens ", When_False =>" =
  [
    ",", "when_false", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_24 : expectedTokens ")))))" =
  [
    ")", ")", ")", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_25 : expectedTokens "(Facts with delta Path => Paths.Refine_Bounds (Facts.Path, Operator.Operator, Left_Length.Value, Right_Length.Value," =
  [
    "(", "facts", "with", "delta", "path", "=>", "paths", ".", "refine_bounds", "(", "facts", ".",
    "path", ",", "operator", ".", "operator", ",", "left_length", ".", "value", ",", "right_length",
    ".", "value", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_26 : expectedTokens "(declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Length.After); Right_Length : constant Length_Result := Length_At (Text, Context, Operator.After, True); begin (if Right_Length.After <= Position then Invalid_Condition (Facts) else (Count => Facts.Count, After => Right_Length.After, Reads => Scalar_Expressions.No_Reads, When_True =>" =
  [
    "(", "declare", "operator", ":", "constant", "comparison_result", ":=", "scalar_comparison_at",
    "(", "text", ",", "left_length", ".", "after", ")", ";", "right_length", ":", "constant",
    "length_result", ":=", "length_at", "(", "text", ",", "context", ",", "operator", ".", "after",
    ",", "true", ")", ";", "begin", "(", "if", "right_length", ".", "after", "<=", "position",
    "then", "invalid_condition", "(", "facts", ")", "else", "(", "count", "=>", "facts", ".",
    "count", ",", "after", "=>", "right_length", ".", "after", ",", "reads", "=>",
    "scalar_expressions", ".", "no_reads", ",", "when_true", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_27 : expectedTokens "(Facts with delta Path => (if Operator.Operator = Paths.Equal then" =
  [
    "(", "facts", "with", "delta", "path", "=>", "(", "if", "operator", ".", "operator", "=",
    "paths", ".", "equal", "then"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_28 : expectedTokens "(declare Left : constant Expression_Result :=" =
  [
    "(", "declare", "left", ":", "constant", "expression_result", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_29 : expectedTokens "; begin (if Left.After /= 0 then (declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left.After); begin (if Operator.After = 0 or else Operator.Operator not in Paths.Equal | Paths.Unequal then Invalid_Condition (Facts) else (declare Right : constant Expression_Result :=" =
  [
    ";", "begin", "(", "if", "left", ".", "after", "/=", "0", "then", "(", "declare", "operator",
    ":", "constant", "comparison_result", ":=", "scalar_comparison_at", "(", "text", ",", "left",
    ".", "after", ")", ";", "begin", "(", "if", "operator", ".", "after", "=", "0", "or", "else",
    "operator", ".", "operator", "not", "in", "paths", ".", "equal", "|", "paths", ".", "unequal",
    "then", "invalid_condition", "(", "facts", ")", "else", "(", "declare", "right", ":", "constant",
    "expression_result", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_30 : expectedTokens "; begin (if Right.After <= Position or else not (Left.Named_Seen or else Right.Named_Seen) or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Left)) or else not Length_Intervals.Fits (Facts.Path, Summary_Of (Right)) then Invalid_Condition (Facts) else (declare Equal_Facts : constant Paths.Context := Length_Intervals.Refine_Equal (Facts.Path, Summary_Of (Left), Summary_Of (Right)); begin (Count => Facts.Count, After => Right.After, Reads =>" =
  [
    ";", "begin", "(", "if", "right", ".", "after", "<=", "position", "or", "else", "not", "(",
    "left", ".", "named_seen", "or", "else", "right", ".", "named_seen", ")", "or", "else", "not",
    "length_intervals", ".", "fits", "(", "facts", ".", "path", ",", "summary_of", "(", "left", ")",
    ")", "or", "else", "not", "length_intervals", ".", "fits", "(", "facts", ".", "path", ",",
    "summary_of", "(", "right", ")", ")", "then", "invalid_condition", "(", "facts", ")", "else",
    "(", "declare", "equal_facts", ":", "constant", "paths", ".", "context", ":=",
    "length_intervals", ".", "refine_equal", "(", "facts", ".", "path", ",", "summary_of", "(",
    "left", ")", ",", "summary_of", "(", "right", ")", ")", ";", "begin", "(", "count", "=>",
    "facts", ".", "count", ",", "after", "=>", "right", ".", "after", ",", "reads", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_31 : expectedTokens ", When_True =>" =
  [
    ",", "when_true", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_32 : expectedTokens ")))))) else Invalid_Condition (Facts)))" =
  [
    ")", ")", ")", ")", ")", ")", "else", "invalid_condition", "(", "facts", ")", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_33 : expectedTokens "Read_Scalar_In_Flow (Text, Context," =
  [
    "read_scalar_in_flow", "(", "text", ",", "context", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_34 : expectedTokens ", Facts, Initials => Initials, Mask_First => Policy.Mask.First, Mask_After => Policy.Mask.After, Array_Reads => Policy.Array_Reads, Catalog => Catalog, Watch => Policy.Watch)" =
  [
    ",", "facts", ",", "initials", "=>", "initials", ",", "mask_first", "=>", "policy", ".", "mask",
    ".", "first", ",", "mask_after", "=>", "policy", ".", "mask", ".", "after", ",", "array_reads",
    "=>", "policy", ".", "array_reads", ",", "catalog", "=>", "catalog", ",", "watch", "=>",
    "policy", ".", "watch", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_35 : expectedTokens "if Position = 0 then Invalid_Condition (Facts) else (declare Choice : constant Relation_Operand := Relation_Operand_At (Text, Context, Position, Catalog => Catalog, Policy => Policy); Left_Length : constant Length_Result := Length_At (Text, Context, Position, False); Left_Scalar : constant Scalar_Expressions.Expression_Result := (if Choice /= Integer_Operand or else Left_Length.After /= 0 then Scalar_Expressions.Invalid else" =
  [
    "if", "position", "=", "0", "then", "invalid_condition", "(", "facts", ")", "else", "(",
    "declare", "choice", ":", "constant", "relation_operand", ":=", "relation_operand_at", "(",
    "text", ",", "context", ",", "position", ",", "catalog", "=>", "catalog", ",", "policy", "=>",
    "policy", ")", ";", "left_length", ":", "constant", "length_result", ":=", "length_at", "(",
    "text", ",", "context", ",", "position", ",", "false", ")", ";", "left_scalar", ":", "constant",
    "scalar_expressions", ".", "expression_result", ":=", "(", "if", "choice", "/=",
    "integer_operand", "or", "else", "left_length", ".", "after", "/=", "0", "then",
    "scalar_expressions", ".", "invalid", "else"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_36 : expectedTokens "); begin (if Choice = Boolean_Operand and then Left_Length.After = 0 then" =
  [
    ")", ";", "begin", "(", "if", "choice", "=", "boolean_operand", "and", "then", "left_length",
    ".", "after", "=", "0", "then"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_37 : expectedTokens "elsif Left_Length.After /= 0 then" =
  [
    "elsif", "left_length", ".", "after", "/=", "0", "then"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_38 : expectedTokens "elsif Left_Scalar.After /= 0 then (declare Operator : constant Comparison_Result := Scalar_Comparison_At (Text, Left_Scalar.After); Right_Scalar : constant Scalar_Expressions.Expression_Result := (if Operator.After = 0 then Scalar_Expressions.Invalid else" =
  [
    "elsif", "left_scalar", ".", "after", "/=", "0", "then", "(", "declare", "operator", ":",
    "constant", "comparison_result", ":=", "scalar_comparison_at", "(", "text", ",", "left_scalar",
    ".", "after", ")", ";", "right_scalar", ":", "constant", "scalar_expressions", ".",
    "expression_result", ":=", "(", "if", "operator", ".", "after", "=", "0", "then",
    "scalar_expressions", ".", "invalid", "else"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_39 : expectedTokens "); begin (if Right_Scalar.After <= Position then Invalid_Condition (Facts) else Scalar_Condition (Text, Context, Position, Operator.After, Facts, Left_Scalar, Right_Scalar, Operator.Operator))) elsif Choice = Integer_Operand or else Context.Pure then Invalid_Condition (Facts) elsif Choice = Character_Operand then" =
  [
    ")", ";", "begin", "(", "if", "right_scalar", ".", "after", "<=", "position", "then",
    "invalid_condition", "(", "facts", ")", "else", "scalar_condition", "(", "text", ",", "context",
    ",", "position", ",", "operator", ".", "after", ",", "facts", ",", "left_scalar", ",",
    "right_scalar", ",", "operator", ".", "operator", ")", ")", ")", "elsif", "choice", "=",
    "integer_operand", "or", "else", "context", ".", "pure", "then", "invalid_condition", "(",
    "facts", ")", "elsif", "choice", "=", "character_operand", "then"] := by normalize_expected_tokens <;> decide +kernel
end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Normalization
