module

public import Silver.ProtectedBodyComponentTokens
public import Silver.ProtectedBodyFooterTokens
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame.Native.TokenWitnesses
open SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem fragment_0 : expectedTokens "Inner.Position = 0" = [
  "inner", ".", "position", "=", "0"
] := by decide +kernel

theorem fragment_1 : expectedTokens "not Packages.Same_Name (Text, (First, Last), Info.Protected_Object)" = [
  "not", "packages", ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "info",
  ".", "protected_object", ")"
] := by decide +kernel

theorem fragment_2 : expectedTokens "Info.Protected_State_Count = 0" = [
  "info", ".", "protected_state_count", "=", "0"
] := by decide +kernel

theorem fragment_3 : expectedTokens "Info.Protected_State_Count /= Info.State_Count" = [
  "info", ".", "protected_state_count", "/=", "info", ".", "state_count"
] := by decide +kernel

theorem fragment_4 : expectedTokens "Info.Protected_Routine_Count = 0" = [
  "info", ".", "protected_routine_count", "=", "0"
] := by decide +kernel

theorem fragment_5 : expectedTokens "Info.Protected_Routine_Count > Info.Routine_Count" = [
  "info", ".", "protected_routine_count", ">", "info", ".", "routine_count"
] := by decide +kernel

theorem fragment_6 : expectedTokens "Info.Completed /= 0" = [
  "info", ".", "completed", "/=", "0"
] := by decide +kernel

theorem fragment_7 : expectedTokens "for I in 1 .. Info.Protected_Routine_Count loop pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0); Name := Info.Routines (I).Spec_Name; if not Packages.Valid_Name (Text, Name) then Outer := Invalid_State; return; end if; Inner := Hide_Outer (Text, Inner, Info, Name); if Inner.Position = 0 then Outer := Invalid_State; return; end if; end loop;" = [
  "for", "i", "in", "1", "..", "info", ".", "protected_routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(",
  "text", ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0", ")", ";", "name",
  ":=", "info", ".", "routines", "(", "i", ")", ".", "spec_name", ";", "if", "not", "packages", ".",
  "valid_name", "(", "text", ",", "name", ")", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end",
  "if", ";", "inner", ":=", "hide_outer", "(", "text", ",", "inner", ",", "info", ",", "name", ")",
  ";", "if", "inner", ".", "position", "=", "0", "then", "outer", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "end", "loop", ";"
] := by decide +kernel

theorem fragment_9 : expectedTokens "First : constant Literal_Position := Skip_At (Text, Package_Word (Text, Package_Word (Text, Outer.Position," = [
  "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "package_word", "(", "text", ",", "package_word",
  "(", "text", ",", "outer", ".", "position", ","
] := by decide +kernel

theorem fragment_10 : expectedTokens ")); Last : constant Literal_Position := Name_After (Text, First); Inner : Parser_State := (Outer with delta Position => Take_Token (Text, Last, Is_Keyword)); Name : Packages.Name_Span; Cell : Packages.State_Declaration; Before, End_First, End_After : Literal_Position; begin if" = [
  ")", ")", ";", "last", ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "first", ")",
  ";", "inner", ":", "parser_state", ":=", "(", "outer", "with", "delta", "position", "=>", "take_token", "(", "text",
  ",", "last", ",", "is_keyword", ")", ")", ";", "name", ":", "packages", ".", "name_span", ";", "cell",
  ":", "packages", ".", "state_declaration", ";", "before", ",", "end_first", ",", "end_after", ":", "literal_position", ";", "begin",
  "if"
] := by decide +kernel

theorem fragment_11 : expectedTokens "then Outer := Invalid_State; return; end if; Info.Protected_Body_Name := (First, Last);" = [
  "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "info", ".", "protected_body_name", ":=",
  "(", "first", ",", "last", ")", ";"
] := by decide +kernel

theorem opening_eq : literal "protected" = ["\"protected\""] := by decide +kernel

theorem keyword_eq : literal "body" = ["\"body\""] := by decide +kernel

/-- Assemble only the checked token lists; the full lexer is checked in
separate fixed-fragment witnesses to bound kernel reduction memory. -/
theorem render_eq : implementation.render = [
  "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "package_word", "(", "text", ",", "package_word",
  "(", "text", ",", "outer", ".", "position", ",", "\"protected\"", ")", ",", "\"body\"", ")", ")", ";",
  "last", ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "first", ")", ";", "inner", ":",
  "parser_state", ":=", "(", "outer", "with", "delta", "position", "=>", "take_token", "(", "text", ",", "last", ",",
  "is_keyword", ")", ")", ";", "name", ":", "packages", ".", "name_span", ";", "cell", ":", "packages", ".",
  "state_declaration", ";", "before", ",", "end_first", ",", "end_after", ":", "literal_position", ";", "begin", "if", "inner", ".",
  "position", "=", "0", "or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first",
  ",", "last", ")", ",", "info", ".", "protected_object", ")", "or", "else", "info", ".", "protected_state_count", "=",
  "0", "or", "else", "info", ".", "protected_state_count", "/=", "info", ".", "state_count", "or", "else", "info", ".",
  "protected_routine_count", "=", "0", "or", "else", "info", ".", "protected_routine_count", ">", "info", ".", "routine_count", "or", "else",
  "info", ".", "completed", "/=", "0", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "info", ".", "protected_body_name", ":=", "(", "first", ",", "last", ")", ";", "for", "i", "in",
  "1", "..", "info", ".", "protected_routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "inner",
  ")", "and", "then", "inner", ".", "position", ">", "0", ")", ";", "name", ":=", "info", ".",
  "routines", "(", "i", ")", ".", "spec_name", ";", "if", "not", "packages", ".", "valid_name", "(", "text",
  ",", "name", ")", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "inner",
  ":=", "hide_outer", "(", "text", ",", "inner", ",", "info", ",", "name", ")", ";", "if", "inner",
  ".", "position", "=", "0", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";",
  "end", "loop", ";", "for", "i", "in", "1", "..", "info", ".", "protected_state_count", "loop", "pragma", "loop_invariant",
  "(", "valid_state", "(", "text", ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0",
  ")", ";", "cell", ":=", "info", ".", "states", "(", "i", ")", ";", "if", "not", "packages",
  ".", "valid_name", "(", "text", ",", "cell", ".", "name", ")", "then", "outer", ":=", "invalid_state", ";",
  "return", ";", "end", "if", ";", "inner", ":=", "hide_outer", "(", "text", ",", "inner", ",", "info",
  ",", "cell", ".", "name", ")", ";", "if", "inner", ".", "position", "=", "0", "then", "outer",
  ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "append_package_formal", "(", "inner", ",", "cell", ".",
  "name", ",", "(", "cell", ".", "type_name", ",", "cell", ".", "type_name", ".", "after", ",", "cell",
  ".", "kind", ",", "cell", ".", "declared_bounds", ",", "cell", ".", "type_identity", ")", ",", "procedures", ".",
  "input_output", ")", ";", "if", "inner", ".", "position", "=", "0", "or", "else", "not", "valid_state", "(",
  "text", ",", "inner", ")", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";",
  "end", "loop", ";", "while", "info", ".", "completed", "<", "info", ".", "protected_routine_count", "loop", "pragma", "loop_invariant",
  "(", "valid_state", "(", "text", ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0",
  ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "info", ".", "completed", ")", ";", "before", ":=",
  "inner", ".", "position", ";", "package_completion_at", "(", "text", ",", "inner", ",", "info", ")", ";", "if",
  "inner", ".", "position", "<=", "before", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if",
  ";", "end", "loop", ";", "end_first", ":=", "skip_at", "(", "text", ",", "take_token", "(", "text", ",",
  "inner", ".", "position", ",", "end_keyword", ")", ")", ";", "end_after", ":=", "name_after", "(", "text", ",",
  "end_first", ")", ";", "info", ".", "protected_body_end", ":=", "(", "end_first", ",", "end_after", ")", ";", "before",
  ":=", "take_token", "(", "text", ",", "end_after", ",", "semicolon", ")", ";", "if", "before", "<=", "outer",
  ".", "position", "or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "info", ".", "protected_object",
  ",", "info", ".", "protected_body_end", ")", "then", "outer", ":=", "invalid_state", ";", "else", "outer", ".", "position",
  ":=", "before", ";", "end", "if", ";", "end", "protected_body_at", ";"
] := by
  simp only [Body.render, implementation, Guard.render, Stage.render, List.map_cons, List.map_nil,
    opening_eq, keyword_eq, fragment_0, fragment_1, fragment_2, fragment_3, fragment_4, fragment_5, fragment_6, fragment_7, fragment_8, fragment_9, fragment_10, fragment_11, fragment_12]
  decide +kernel

end Silver.Packages.ProtectedObjects.BodyFrame.Native.TokenWitnesses
