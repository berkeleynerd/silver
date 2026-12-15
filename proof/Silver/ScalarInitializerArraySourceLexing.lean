module

public import Silver.SourceTokenNormalization

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Initializers.NativeArrayModels.SourceNormalization
open SourceBridge

/-! Complete lexical leaves of the unchanged array contract and worker renderers.
The four runtime posts and two cell clauses retain their exact concrete strings. -/

theorem leaf_0 : expectedTokens "Component_Bounds : Scalars.Interval;" =
  [
    "component_bounds", ":", "scalars", ".", "interval", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_1 : expectedTokens "Component_Bounds," =
  [
    "component_bounds", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_2 : expectedTokens "Value : constant Scalar_Expressions.Expression_Result := Integer_Initializer (Text, Source_State, Position, Mask_First, Mask_After, Catalog);" =
  [
    "value", ":", "constant", "scalar_expressions", ".", "expression_result", ":=",
    "integer_initializer", "(", "text", ",", "source_state", ",", "position", ",", "mask_first", ",",
    "mask_after", ",", "catalog", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_3 : expectedTokens "Value : constant Input_Result := Boolean_Initializer_Model (Text, Source_State, Position, Mask_First, Mask_After, Catalog);" =
  [
    "value", ":", "constant", "input_result", ":=", "boolean_initializer_model", "(", "text", ",",
    "source_state", ",", "position", ",", "mask_first", ",", "mask_after", ",", "catalog", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_4 : expectedTokens "Value.After" =
  [
    "value", ".", "after"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_5 : expectedTokens "Value.After = 0 or else Scalars.Is_Empty (Value.Bounds) or else Value.Bounds.Lower < Component_Bounds.Lower or else Value.Bounds.Upper > Component_Bounds.Upper" =
  [
    "value", ".", "after", "=", "0", "or", "else", "scalars", ".", "is_empty", "(", "value", ".",
    "bounds", ")", "or", "else", "value", ".", "bounds", ".", "lower", "<", "component_bounds", ".",
    "lower", "or", "else", "value", ".", "bounds", ".", "upper", ">", "component_bounds", ".",
    "upper"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_6 : expectedTokens "Value.After = 0" =
  [
    "value", ".", "after", "=", "0"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_7 : expectedTokens "Value.Bounds" =
  [
    "value", ".", "bounds"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_8 : expectedTokens "(0, 0)" =
  [
    "(", "0", ",", "0", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_9 : expectedTokens "(Text : String; Source_State, Result_State : Parser_State; Position : Literal_Position; Length, Parsed : Array_Bindings.Element_Count;" =
  [
    "(", "text", ":", "string", ";", "source_state", ",", "result_state", ":", "parser_state", ";",
    "position", ":", "literal_position", ";", "length", ",", "parsed", ":", "array_bindings", ".",
    "element_count", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_10 : expectedTokens "Mask_First, Mask_After : Literal_Position; Catalog : Function_Catalog) return Parser_State" =
  [
    "mask_first", ",", "mask_after", ":", "literal_position", ";", "catalog", ":",
    "function_catalog", ")", "return", "parser_state"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_11 : expectedTokens "if Position = 0 then Invalid_State elsif Parsed = Length then (Result_State with delta Position => Position) else" =
  [
    "if", "position", "=", "0", "then", "invalid_state", "elsif", "parsed", "=", "length", "then",
    "(", "result_state", "with", "delta", "position", "=>", "position", ")", "else"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_12 : expectedTokens "(declare" =
  [
    "(", "declare"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_13 : expectedTokens "begin (if" =
  [
    "begin", "(", "if"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_14 : expectedTokens "then Invalid_State else" =
  [
    "then", "invalid_state", "else"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_15 : expectedTokens "(declare Next_State : constant Parser_State := Put_Array_Value (Result_State," =
  [
    "(", "declare", "next_state", ":", "constant", "parser_state", ":=", "put_array_value", "(",
    "result_state", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_16 : expectedTokens ", Value.Reads);" =
  [
    ",", "value", ".", "reads", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_17 : expectedTokens "Next_Position : constant Literal_Position := (if Parsed + 1 < Length then Take_Token (Text," =
  [
    "next_position", ":", "constant", "literal_position", ":=", "(", "if", "parsed", "+", "1", "<",
    "length", "then", "take_token", "(", "text", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_18 : expectedTokens ", Comma) else" =
  [
    ",", "comma", ")", "else"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_19 : expectedTokens "); begin" =
  [
    ")", ";", "begin"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_20 : expectedTokens "(Text, Source_State, Next_State, Next_Position, Length, Parsed + 1," =
  [
    "(", "text", ",", "source_state", ",", "next_state", ",", "next_position", ",", "length", ",",
    "parsed", "+", "1", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_21 : expectedTokens "Mask_First, Mask_After, Catalog))))" =
  [
    "mask_first", ",", "mask_after", ",", "catalog", ")", ")", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_22 : expectedTokens "State with delta Direct_Uses => Names.With_Validity_Query (State.Direct_Uses, Reads.Queries_Validity), Direct_Callees => Packages.Union_Callees (State.Direct_Callees, Reads.Direct_Callees), Array_Names => (State.Array_Names with delta Used => State.Array_Names.Used + 1, Values =>" =
  [
    "state", "with", "delta", "direct_uses", "=>", "names", ".", "with_validity_query", "(", "state",
    ".", "direct_uses", ",", "reads", ".", "queries_validity", ")", ",", "direct_callees", "=>",
    "packages", ".", "union_callees", "(", "state", ".", "direct_callees", ",", "reads", ".",
    "direct_callees", ")", ",", "array_names", "=>", "(", "state", ".", "array_names", "with",
    "delta", "used", "=>", "state", ".", "array_names", ".", "used", "+", "1", ",", "values", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_23 : expectedTokens "(State.Array_Names.Values with delta State.Array_Names.Used + 1 => Value))" =
  [
    "(", "state", ".", "array_names", ".", "values", "with", "delta", "state", ".", "array_names",
    ".", "used", "+", "1", "=>", "value", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_24 : expectedTokens "Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Valid_Function_Catalog (Text, Catalog)" =
  [
    "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..",
    "max_source_length", "and", "then", "valid_function_catalog", "(", "text", ",", "catalog", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_25 : expectedTokens "and then Mask_After <= Text'Last + 1" =
  [
    "and", "then", "mask_after", "<=", "text", "'", "last", "+", "1"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_26 : expectedTokens "and then Valid_State (Text, Source_State) and then Valid_State (Text, Result_State)" =
  [
    "and", "then", "valid_state", "(", "text", ",", "source_state", ")", "and", "then",
    "valid_state", "(", "text", ",", "result_state", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_27 : expectedTokens "and then Position <= Text'Last + 1 and then Parsed <= Length" =
  [
    "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and", "then", "parsed", "<=",
    "length"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_28 : expectedTokens "and then Valid_Name_State (Text, Mask_First, Mask_After)" =
  [
    "and", "then", "valid_name_state", "(", "text", ",", "mask_first", ",", "mask_after", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_29 : expectedTokens "and then Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used" =
  [
    "and", "then", "length", "<=", "array_bindings", ".", "max_elements", "-", "source_state", ".",
    "array_names", ".", "used"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_30 : expectedTokens "and then Result_State.Array_Names.Used = Source_State.Array_Names.Used + Parsed" =
  [
    "and", "then", "result_state", ".", "array_names", ".", "used", "=", "source_state", ".",
    "array_names", ".", "used", "+", "parsed"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_31 : expectedTokens "with Ghost => Static, Global => null, Pre =>" =
  [
    "with", "ghost", "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_32 : expectedTokens ", Post =>" =
  [
    ",", "post", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_33 : expectedTokens ", Subprogram_Variant => (Decreases => Length - Parsed)" =
  [
    ",", "subprogram_variant", "=>", "(", "decreases", "=>", "length", "-", "parsed", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_34 : expectedTokens "'Result" =
  [
    "'", "result"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_35 : expectedTokens "(Text, Source_State, Result_State, Position, Length, Parsed," =
  [
    "(", "text", ",", "source_state", ",", "result_state", ",", "position", ",", "length", ",",
    "parsed", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_36 : expectedTokens "Mask_First, Mask_After, Catalog)" =
  [
    "mask_first", ",", "mask_after", ",", "catalog", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_37 : expectedTokens "with Global => null, Pre =>" =
  [
    "with", "global", "=>", "null", ",", "pre", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_38 : expectedTokens ", Post => (Runtime =>" =
  [
    ",", "post", "=>", "(", "runtime", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_39 : expectedTokens ", Static =>" =
  [
    ",", "static", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_40 : expectedTokens "and then Same_Parser_State (" =
  [
    "and", "then", "same_parser_state", "("] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_41 : expectedTokens "(Text, Source_State," =
  [
    "(", "text", ",", "source_state", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_42 : expectedTokens "Lemma_Parser_State_Equality (Invalid_State," =
  [
    "lemma_parser_state_equality", "(", "invalid_state", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_43 : expectedTokens "return Invalid_State;" =
  [
    "return", "invalid_state", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_44 : expectedTokens "Value : constant Scalar_Expressions.Expression_Result := Integer_Initializer (Text, Source_State, Current, Mask_First, Mask_After, Catalog);" =
  [
    "value", ":", "constant", "scalar_expressions", ".", "expression_result", ":=",
    "integer_initializer", "(", "text", ",", "source_state", ",", "current", ",", "mask_first", ",",
    "mask_after", ",", "catalog", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_45 : expectedTokens "Value : constant Input_Result := Boolean_Initializer (Text, Source_State, Current, Mask_First, Mask_After, Catalog);" =
  [
    "value", ":", "constant", "input_result", ":=", "boolean_initializer", "(", "text", ",",
    "source_state", ",", "current", ",", "mask_first", ",", "mask_after", ",", "catalog", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_46 : expectedTokens "pragma Loop_Invariant (Parsed_Count in Parsed .. Length);" =
  [
    "pragma", "loop_invariant", "(", "parsed_count", "in", "parsed", "..", "length", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_47 : expectedTokens "pragma Loop_Invariant (Length <= Array_Bindings.Max_Elements - Source_State.Array_Names.Used);" =
  [
    "pragma", "loop_invariant", "(", "length", "<=", "array_bindings", ".", "max_elements", "-",
    "source_state", ".", "array_names", ".", "used", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_48 : expectedTokens "pragma Loop_Invariant (Result.Array_Names.Used = Source_State.Array_Names.Used + Parsed_Count);" =
  [
    "pragma", "loop_invariant", "(", "result", ".", "array_names", ".", "used", "=", "source_state",
    ".", "array_names", ".", "used", "+", "parsed_count", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_49 : expectedTokens "pragma Loop_Invariant (Current in Position .. Text'Last + 1); pragma Loop_Invariant (Valid_State (Text, Result));" =
  [
    "pragma", "loop_invariant", "(", "current", "in", "position", "..", "text", "'", "last", "+",
    "1", ")", ";", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "result", ")",
    ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_50 : expectedTokens "pragma Loop_Invariant (Result = (Result_State with delta Direct_Callees => Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Result.Array_Names.Used, Values => Result.Array_Names.Values)));" =
  [
    "pragma", "loop_invariant", "(", "result", "=", "(", "result_state", "with", "delta",
    "direct_callees", "=>", "result", ".", "direct_callees", ",", "direct_uses", "=>", "names", ".",
    "with_validity_query", "(", "result_state", ".", "direct_uses", ",", "result", ".",
    "direct_uses", "(", "names", ".", "validity_call", ")", ")", ",", "array_names", "=>", "(",
    "result_state", ".", "array_names", "with", "delta", "used", "=>", "result", ".", "array_names",
    ".", "used", ",", "values", "=>", "result", ".", "array_names", ".", "values", ")", ")", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_51 : expectedTokens "pragma Loop_Invariant (for all Slot in 1 .. Result_State.Array_Names.Used => Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot));" =
  [
    "pragma", "loop_invariant", "(", "for", "all", "slot", "in", "1", "..", "result_state", ".",
    "array_names", ".", "used", "=>", "result", ".", "array_names", ".", "values", "(", "slot", ")",
    "=", "result_state", ".", "array_names", ".", "values", "(", "slot", ")", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_52 : expectedTokens "pragma Loop_Invariant (for all Slot in Result_State.Array_Names.Used + 1 .. Result.Array_Names.Used =>" =
  [
    "pragma", "loop_invariant", "(", "for", "all", "slot", "in", "result_state", ".", "array_names",
    ".", "used", "+", "1", "..", "result", ".", "array_names", ".", "used", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_53 : expectedTokens "pragma Loop_Invariant (Static =>" =
  [
    "pragma", "loop_invariant", "(", "static", "=>"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_54 : expectedTokens "pragma Loop_Invariant (Static => Same_Parser_State (" =
  [
    "pragma", "loop_invariant", "(", "static", "=>", "same_parser_state", "("] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_55 : expectedTokens "));" =
  [
    ")", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_56 : expectedTokens "pragma Loop_Variant (Increases => Parsed_Count);" =
  [
    "pragma", "loop_variant", "(", "increases", "=>", "parsed_count", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_57 : expectedTokens "with Ghost => Static;" =
  [
    "with", "ghost", "=>", "static", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_58 : expectedTokens "declare Before : constant Parser_State := Result" =
  [
    "declare", "before", ":", "constant", "parser_state", ":=", "result"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_59 : expectedTokens "Tail : constant Parser_State :=" =
  [
    "tail", ":", "constant", "parser_state", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_60 : expectedTokens "begin pragma Assert (Static => Same_Parser_State (Result, Before));" =
  [
    "begin", "pragma", "assert", "(", "static", "=>", "same_parser_state", "(", "result", ",",
    "before", ")", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_61 : expectedTokens "Lemma_Boolean_Array_Values_Step (Text, Source_State, Before, Current, Length, Parsed_Count, Mask_First, Mask_After, Catalog, Value);" =
  [
    "lemma_boolean_array_values_step", "(", "text", ",", "source_state", ",", "before", ",",
    "current", ",", "length", ",", "parsed_count", ",", "mask_first", ",", "mask_after", ",",
    "catalog", ",", "value", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_62 : expectedTokens "if" =
  [
    "if"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_63 : expectedTokens "end if; declare Next_State : constant Parser_State := Put_Array_Value (Before," =
  [
    "end", "if", ";", "declare", "next_state", ":", "constant", "parser_state", ":=",
    "put_array_value", "(", "before", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_64 : expectedTokens ", Value.Reads)" =
  [
    ",", "value", ".", "reads", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_65 : expectedTokens "Next_Position : constant Literal_Position := (if Parsed_Count + 1 < Length then Take_Token (Text," =
  [
    "next_position", ":", "constant", "literal_position", ":=", "(", "if", "parsed_count", "+", "1",
    "<", "length", "then", "take_token", "(", "text", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_66 : expectedTokens "Next_Parsed : constant Array_Bindings.Element_Count := Parsed_Count + 1" =
  [
    "next_parsed", ":", "constant", "array_bindings", ".", "element_count", ":=", "parsed_count",
    "+", "1"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_67 : expectedTokens "begin pragma Assert (Static => Tail =" =
  [
    "begin", "pragma", "assert", "(", "static", "=>", "tail", "="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_68 : expectedTokens "Parsed_Count := Parsed_Count + 1; Result := Put_Array_Value (Result," =
  [
    "parsed_count", ":=", "parsed_count", "+", "1", ";", "result", ":=", "put_array_value", "(",
    "result", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_69 : expectedTokens ", Value.Reads); Current :=" =
  [
    ",", "value", ".", "reads", ")", ";", "current", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_70 : expectedTokens "if Parsed_Count < Length then Current := Take_Token (Text, Current, Comma); if Current = 0 then" =
  [
    "if", "parsed_count", "<", "length", "then", "current", ":=", "take_token", "(", "text", ",",
    "current", ",", "comma", ")", ";", "if", "current", "=", "0", "then"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_71 : expectedTokens "end if; end if;" =
  [
    "end", "if", ";", "end", "if", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_72 : expectedTokens "pragma Assert (Static => Result = Next_State and then Current = Next_Position and then Parsed_Count = Next_Parsed);" =
  [
    "pragma", "assert", "(", "static", "=>", "result", "=", "next_state", "and", "then", "current",
    "=", "next_position", "and", "then", "parsed_count", "=", "next_parsed", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_73 : expectedTokens "pragma Assert (Static => Same_Parser_State (Result, Next_State)); pragma Assert (Static => Tail =" =
  [
    "pragma", "assert", "(", "static", "=>", "same_parser_state", "(", "result", ",", "next_state",
    ")", ")", ";", "pragma", "assert", "(", "static", "=>", "tail", "="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_74 : expectedTokens ");" =
  [
    ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_75 : expectedTokens "Lemma_Parser_State_Same (" =
  [
    "lemma_parser_state_same", "("] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_76 : expectedTokens "end; end;" =
  [
    "end", ";", "end", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_77 : expectedTokens "(Result with delta Position => Current)" =
  [
    "(", "result", "with", "delta", "position", "=>", "current", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_78 : expectedTokens "declare Completed : constant Parser_State :=" =
  [
    "declare", "completed", ":", "constant", "parser_state", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_79 : expectedTokens "with Ghost => Static; begin" =
  [
    "with", "ghost", "=>", "static", ";", "begin"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_80 : expectedTokens "pragma Assert (Static => Completed =" =
  [
    "pragma", "assert", "(", "static", "=>", "completed", "="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_81 : expectedTokens "); end; return" =
  [
    ")", ";", "end", ";", "return"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_82 : expectedTokens "return Final_State : constant Parser_State :=" =
  [
    "return", "final_state", ":", "constant", "parser_state", ":="] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_83 : expectedTokens "do pragma Assert (Static => Completed = Final_State); pragma Assert (Static => Valid_State (Text, Final_State));" =
  [
    "do", "pragma", "assert", "(", "static", "=>", "completed", "=", "final_state", ")", ";",
    "pragma", "assert", "(", "static", "=>", "valid_state", "(", "text", ",", "final_state", ")",
    ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_84 : expectedTokens "Lemma_Parser_State_Same (Completed, Final_State);" =
  [
    "lemma_parser_state_same", "(", "completed", ",", "final_state", ")", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_85 : expectedTokens "Lemma_Parser_State_Equality (Final_State," =
  [
    "lemma_parser_state_equality", "(", "final_state", ","] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_86 : expectedTokens "); end return; end;" =
  [
    ")", ";", "end", "return", ";", "end", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_87 : expectedTokens "Result : Parser_State := Result_State; Current : Literal_Position := Position; Parsed_Count : Array_Bindings.Element_Count := Parsed;" =
  [
    "result", ":", "parser_state", ":=", "result_state", ";", "current", ":", "literal_position",
    ":=", "position", ";", "parsed_count", ":", "array_bindings", ".", "element_count", ":=",
    "parsed", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_88 : expectedTokens "begin if Current = 0 then" =
  [
    "begin", "if", "current", "=", "0", "then"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_89 : expectedTokens "end if; while Parsed_Count < Length loop" =
  [
    "end", "if", ";", "while", "parsed_count", "<", "length", "loop"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_90 : expectedTokens "end loop;" =
  [
    "end", "loop", ";"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_91 : expectedTokens "Valid_State (Text, array_values_model'Result) and then (if array_values_model'Result.Position /= 0 then array_values_model'Result.Position >= Position and then array_values_model'Result = (Result_State with delta Position => array_values_model'Result.Position, Direct_Callees => array_values_model'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, array_values_model'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => array_values_model'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => array_values_model'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => not Scalars.Is_Empty (array_values_model'Result.Array_Names.Values (Slot)) and then array_values_model'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then array_values_model'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper))" =
  [
    "valid_state", "(", "text", ",", "array_values_model", "'", "result", ")", "and", "then", "(",
    "if", "array_values_model", "'", "result", ".", "position", "/=", "0", "then",
    "array_values_model", "'", "result", ".", "position", ">=", "position", "and", "then",
    "array_values_model", "'", "result", "=", "(", "result_state", "with", "delta", "position", "=>",
    "array_values_model", "'", "result", ".", "position", ",", "direct_callees", "=>",
    "array_values_model", "'", "result", ".", "direct_callees", ",", "direct_uses", "=>", "names",
    ".", "with_validity_query", "(", "result_state", ".", "direct_uses", ",", "array_values_model",
    "'", "result", ".", "direct_uses", "(", "names", ".", "validity_call", ")", ")", ",",
    "array_names", "=>", "(", "result_state", ".", "array_names", "with", "delta", "used", "=>",
    "source_state", ".", "array_names", ".", "used", "+", "length", ",", "values", "=>",
    "array_values_model", "'", "result", ".", "array_names", ".", "values", ")", ")", "and", "then",
    "(", "for", "all", "slot", "in", "1", "..", "result_state", ".", "array_names", ".", "used",
    "=>", "array_values_model", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")",
    "=", "result_state", ".", "array_names", ".", "values", "(", "slot", ")", ")", "and", "then",
    "(", "for", "all", "slot", "in", "result_state", ".", "array_names", ".", "used", "+", "1", "..",
    "source_state", ".", "array_names", ".", "used", "+", "length", "=>", "not", "scalars", ".",
    "is_empty", "(", "array_values_model", "'", "result", ".", "array_names", ".", "values", "(",
    "slot", ")", ")", "and", "then", "array_values_model", "'", "result", ".", "array_names", ".",
    "values", "(", "slot", ")", ".", "lower", ">=", "component_bounds", ".", "lower", "and", "then",
    "array_values_model", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")", ".",
    "upper", "<=", "component_bounds", ".", "upper", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_92 : expectedTokens "Valid_State (Text, array_values_at'Result) and then (if array_values_at'Result.Position /= 0 then array_values_at'Result.Position >= Position and then array_values_at'Result = (Result_State with delta Position => array_values_at'Result.Position, Direct_Callees => array_values_at'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, array_values_at'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => array_values_at'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => array_values_at'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => not Scalars.Is_Empty (array_values_at'Result.Array_Names.Values (Slot)) and then array_values_at'Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then array_values_at'Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper))" =
  [
    "valid_state", "(", "text", ",", "array_values_at", "'", "result", ")", "and", "then", "(", "if",
    "array_values_at", "'", "result", ".", "position", "/=", "0", "then", "array_values_at", "'",
    "result", ".", "position", ">=", "position", "and", "then", "array_values_at", "'", "result",
    "=", "(", "result_state", "with", "delta", "position", "=>", "array_values_at", "'", "result",
    ".", "position", ",", "direct_callees", "=>", "array_values_at", "'", "result", ".",
    "direct_callees", ",", "direct_uses", "=>", "names", ".", "with_validity_query", "(",
    "result_state", ".", "direct_uses", ",", "array_values_at", "'", "result", ".", "direct_uses",
    "(", "names", ".", "validity_call", ")", ")", ",", "array_names", "=>", "(", "result_state", ".",
    "array_names", "with", "delta", "used", "=>", "source_state", ".", "array_names", ".", "used",
    "+", "length", ",", "values", "=>", "array_values_at", "'", "result", ".", "array_names", ".",
    "values", ")", ")", "and", "then", "(", "for", "all", "slot", "in", "1", "..", "result_state",
    ".", "array_names", ".", "used", "=>", "array_values_at", "'", "result", ".", "array_names", ".",
    "values", "(", "slot", ")", "=", "result_state", ".", "array_names", ".", "values", "(", "slot",
    ")", ")", "and", "then", "(", "for", "all", "slot", "in", "result_state", ".", "array_names",
    ".", "used", "+", "1", "..", "source_state", ".", "array_names", ".", "used", "+", "length",
    "=>", "not", "scalars", ".", "is_empty", "(", "array_values_at", "'", "result", ".",
    "array_names", ".", "values", "(", "slot", ")", ")", "and", "then", "array_values_at", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", ".", "lower", ">=",
    "component_bounds", ".", "lower", "and", "then", "array_values_at", "'", "result", ".",
    "array_names", ".", "values", "(", "slot", ")", ".", "upper", "<=", "component_bounds", ".",
    "upper", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_93 : expectedTokens "Valid_State (Text, boolean_array_values_model'Result) and then (if boolean_array_values_model'Result.Position /= 0 then boolean_array_values_model'Result.Position >= Position and then boolean_array_values_model'Result = (Result_State with delta Position => boolean_array_values_model'Result.Position, Direct_Callees => boolean_array_values_model'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, boolean_array_values_model'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => boolean_array_values_model'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => boolean_array_values_model'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => boolean_array_values_model'Result.Array_Names.Values (Slot) = (0, 0)))" =
  [
    "valid_state", "(", "text", ",", "boolean_array_values_model", "'", "result", ")", "and", "then",
    "(", "if", "boolean_array_values_model", "'", "result", ".", "position", "/=", "0", "then",
    "boolean_array_values_model", "'", "result", ".", "position", ">=", "position", "and", "then",
    "boolean_array_values_model", "'", "result", "=", "(", "result_state", "with", "delta",
    "position", "=>", "boolean_array_values_model", "'", "result", ".", "position", ",",
    "direct_callees", "=>", "boolean_array_values_model", "'", "result", ".", "direct_callees", ",",
    "direct_uses", "=>", "names", ".", "with_validity_query", "(", "result_state", ".",
    "direct_uses", ",", "boolean_array_values_model", "'", "result", ".", "direct_uses", "(",
    "names", ".", "validity_call", ")", ")", ",", "array_names", "=>", "(", "result_state", ".",
    "array_names", "with", "delta", "used", "=>", "source_state", ".", "array_names", ".", "used",
    "+", "length", ",", "values", "=>", "boolean_array_values_model", "'", "result", ".",
    "array_names", ".", "values", ")", ")", "and", "then", "(", "for", "all", "slot", "in", "1",
    "..", "result_state", ".", "array_names", ".", "used", "=>", "boolean_array_values_model", "'",
    "result", ".", "array_names", ".", "values", "(", "slot", ")", "=", "result_state", ".",
    "array_names", ".", "values", "(", "slot", ")", ")", "and", "then", "(", "for", "all", "slot",
    "in", "result_state", ".", "array_names", ".", "used", "+", "1", "..", "source_state", ".",
    "array_names", ".", "used", "+", "length", "=>", "boolean_array_values_model", "'", "result",
    ".", "array_names", ".", "values", "(", "slot", ")", "=", "(", "0", ",", "0", ")", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_94 : expectedTokens "Valid_State (Text, boolean_array_values_at'Result) and then (if boolean_array_values_at'Result.Position /= 0 then boolean_array_values_at'Result.Position >= Position and then boolean_array_values_at'Result = (Result_State with delta Position => boolean_array_values_at'Result.Position, Direct_Callees => boolean_array_values_at'Result.Direct_Callees, Direct_Uses => Names.With_Validity_Query (Result_State.Direct_Uses, boolean_array_values_at'Result.Direct_Uses (Names.Validity_Call)), Array_Names => (Result_State.Array_Names with delta Used => Source_State.Array_Names.Used + Length, Values => boolean_array_values_at'Result.Array_Names.Values)) and then (for all Slot in 1 .. Result_State.Array_Names.Used => boolean_array_values_at'Result.Array_Names.Values (Slot) = Result_State.Array_Names.Values (Slot)) and then (for all Slot in Result_State.Array_Names.Used + 1 .. Source_State.Array_Names.Used + Length => boolean_array_values_at'Result.Array_Names.Values (Slot) = (0, 0)))" =
  [
    "valid_state", "(", "text", ",", "boolean_array_values_at", "'", "result", ")", "and", "then",
    "(", "if", "boolean_array_values_at", "'", "result", ".", "position", "/=", "0", "then",
    "boolean_array_values_at", "'", "result", ".", "position", ">=", "position", "and", "then",
    "boolean_array_values_at", "'", "result", "=", "(", "result_state", "with", "delta", "position",
    "=>", "boolean_array_values_at", "'", "result", ".", "position", ",", "direct_callees", "=>",
    "boolean_array_values_at", "'", "result", ".", "direct_callees", ",", "direct_uses", "=>",
    "names", ".", "with_validity_query", "(", "result_state", ".", "direct_uses", ",",
    "boolean_array_values_at", "'", "result", ".", "direct_uses", "(", "names", ".", "validity_call",
    ")", ")", ",", "array_names", "=>", "(", "result_state", ".", "array_names", "with", "delta",
    "used", "=>", "source_state", ".", "array_names", ".", "used", "+", "length", ",", "values",
    "=>", "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values", ")", ")",
    "and", "then", "(", "for", "all", "slot", "in", "1", "..", "result_state", ".", "array_names",
    ".", "used", "=>", "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values",
    "(", "slot", ")", "=", "result_state", ".", "array_names", ".", "values", "(", "slot", ")", ")",
    "and", "then", "(", "for", "all", "slot", "in", "result_state", ".", "array_names", ".", "used",
    "+", "1", "..", "source_state", ".", "array_names", ".", "used", "+", "length", "=>",
    "boolean_array_values_at", "'", "result", ".", "array_names", ".", "values", "(", "slot", ")",
    "=", "(", "0", ",", "0", ")", ")", ")"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_95 : expectedTokens "not Scalars.Is_Empty (Result.Array_Names.Values (Slot)) and then Result.Array_Names.Values (Slot).Lower >= Component_Bounds.Lower and then Result.Array_Names.Values (Slot).Upper <= Component_Bounds.Upper" =
  [
    "not", "scalars", ".", "is_empty", "(", "result", ".", "array_names", ".", "values", "(", "slot",
    ")", ")", "and", "then", "result", ".", "array_names", ".", "values", "(", "slot", ")", ".",
    "lower", ">=", "component_bounds", ".", "lower", "and", "then", "result", ".", "array_names",
    ".", "values", "(", "slot", ")", ".", "upper", "<=", "component_bounds", ".", "upper"] := by normalize_expected_tokens <;> decide +kernel

theorem leaf_96 : expectedTokens "Result.Array_Names.Values (Slot) = (0, 0)" =
  [
    "result", ".", "array_names", ".", "values", "(", "slot", ")", "=", "(", "0", ",", "0", ")"] := by normalize_expected_tokens <;> decide +kernel

end Silver.ScalarFunctions.Initializers.NativeArrayModels.SourceNormalization
