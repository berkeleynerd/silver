module

public import Silver.ProtectedBodyNative
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.BodyFrame.Native.TokenWitnesses
open SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem footer_0 : expectedTokens "while Info.Completed < Info.Protected_Routine_Count loop pragma Loop_Invariant (Valid_State (Text, Inner) and then Inner.Position > 0);" = [
  "while", "info", ".", "completed", "<", "info", ".", "protected_routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(",
  "text", ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0", ")", ";"
] := by decide +kernel

theorem footer_1 : expectedTokens "pragma Loop_Variant (Increases => Info.Completed); Before := Inner.Position; Package_Completion_At (Text, Inner, Info); if Inner.Position <= Before then Outer := Invalid_State;" = [
  "pragma", "loop_variant", "(", "increases", "=>", "info", ".", "completed", ")", ";", "before", ":=", "inner", ".",
  "position", ";", "package_completion_at", "(", "text", ",", "inner", ",", "info", ")", ";", "if", "inner", ".",
  "position", "<=", "before", "then", "outer", ":=", "invalid_state", ";"
] := by decide +kernel

theorem footer_2 : expectedTokens "return; end if; end loop; End_First := Skip_At (Text, Take_Token (Text, Inner.Position, End_Keyword)); End_After := Name_After (Text, End_First);" = [
  "return", ";", "end", "if", ";", "end", "loop", ";", "end_first", ":=", "skip_at", "(", "text", ",",
  "take_token", "(", "text", ",", "inner", ".", "position", ",", "end_keyword", ")", ")", ";", "end_after", ":=",
  "name_after", "(", "text", ",", "end_first", ")", ";"
] := by decide +kernel

theorem footer_3 : expectedTokens "Info.Protected_Body_End := (End_First, End_After); Before := Take_Token (Text, End_After, Semicolon);" = [
  "info", ".", "protected_body_end", ":=", "(", "end_first", ",", "end_after", ")", ";", "before", ":=", "take_token", "(",
  "text", ",", "end_after", ",", "semicolon", ")", ";"
] := by decide +kernel

theorem footer_4 : expectedTokens "if Before <= Outer.Position or else not Packages.Same_Name (Text, Info.Protected_Object, Info.Protected_Body_End) then Outer := Invalid_State; else Outer.Position := Before;" = [
  "if", "before", "<=", "outer", ".", "position", "or", "else", "not", "packages", ".", "same_name", "(", "text",
  ",", "info", ".", "protected_object", ",", "info", ".", "protected_body_end", ")", "then", "outer", ":=", "invalid_state", ";",
  "else", "outer", ".", "position", ":=", "before", ";"
] := by decide +kernel

theorem footer_5 : expectedTokens "end if; end Protected_Body_At;" = [
  "end", "if", ";", "end", "protected_body_at", ";"
] := by decide +kernel

theorem fragment_12 : footerTokens = [
  "while", "info", ".", "completed", "<", "info", ".", "protected_routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(",
  "text", ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "0", ")", ";", "pragma",
  "loop_variant", "(", "increases", "=>", "info", ".", "completed", ")", ";", "before", ":=", "inner", ".", "position",
  ";", "package_completion_at", "(", "text", ",", "inner", ",", "info", ")", ";", "if", "inner", ".", "position",
  "<=", "before", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "loop",
  ";", "end_first", ":=", "skip_at", "(", "text", ",", "take_token", "(", "text", ",", "inner", ".", "position",
  ",", "end_keyword", ")", ")", ";", "end_after", ":=", "name_after", "(", "text", ",", "end_first", ")", ";",
  "info", ".", "protected_body_end", ":=", "(", "end_first", ",", "end_after", ")", ";", "before", ":=", "take_token", "(",
  "text", ",", "end_after", ",", "semicolon", ")", ";", "if", "before", "<=", "outer", ".", "position", "or",
  "else", "not", "packages", ".", "same_name", "(", "text", ",", "info", ".", "protected_object", ",", "info", ".",
  "protected_body_end", ")", "then", "outer", ":=", "invalid_state", ";", "else", "outer", ".", "position", ":=", "before", ";",
  "end", "if", ";", "end", "protected_body_at", ";"
] := by
  simp only [footerTokens, List.flatMap_cons, List.flatMap_nil, footer_0, footer_1, footer_2, footer_3, footer_4, footer_5]
  decide +kernel

end Silver.Packages.ProtectedObjects.BodyFrame.Native.TokenWitnesses
