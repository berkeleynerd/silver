module

public import Silver.ProtectedOperationHeaderTokens
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Resolution.TokenWitnesses
open SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem operation_0 : expectedTokens "(Catalog.Library_Info.Name_First, Catalog.Library_Info.Name_After)" = [
  "(", "catalog", ".", "library_info", ".", "name_first", ",", "catalog", ".", "library_info", ".", "name_after", ")"
] := by decide +kernel

theorem operation_1 : expectedTokens "Catalog.Library_Info.Protected_Object" = [
  "catalog", ".", "library_info", ".", "protected_object"
] := by decide +kernel

theorem operation_2 : expectedTokens "not Packages.Same_Name (Text," = [
  "not", "packages", ".", "same_name", "(", "text", ","
] := by decide +kernel

theorem operation_3 : expectedTokens "Catalog.Library_Info.Completed" = [
  "catalog", ".", "library_info", ".", "completed"
] := by decide +kernel

theorem operation_4 : expectedTokens "Catalog.Library_Info.Protected_Routine_Count" = [
  "catalog", ".", "library_info", ".", "protected_routine_count"
] := by decide +kernel

theorem operation_5 : expectedTokens "Ref : Scalar_Expressions.Name_Reference; Prefix, Member : Packages.Name_Span; begin" = [
  "ref", ":", "scalar_expressions", ".", "name_reference", ";", "prefix", ",", "member", ":", "packages", ".", "name_span", ";",
  "begin"
] := by decide +kernel

theorem operation_6 : expectedTokens "if not Catalog.Allows_Protected_Calls or else Catalog.Role not in Main_Unit | Package_Routine or else Catalog.Library_Info.Protected_Object = Packages.No_Name then return No_Protected_Reference; end if;" = [
  "if", "not", "catalog", ".", "allows_protected_calls", "or", "else", "catalog", ".", "role", "not", "in", "main_unit", "|",
  "package_routine", "or", "else", "catalog", ".", "library_info", ".", "protected_object", "=", "packages", ".", "no_name", "then", "return",
  "no_protected_reference", ";", "end", "if", ";"
] := by decide +kernel

theorem operation_7 : expectedTokens "Ref := Scalar_Expressions.Read_Reference (Text, Position); Prefix := (Ref.Qualifier_First, Ref.Qualifier_After); Member := (Ref.First, Ref.After);" = [
  "ref", ":=", "scalar_expressions", ".", "read_reference", "(", "text", ",", "position", ")", ";", "prefix", ":=", "(",
  "ref", ".", "qualifier_first", ",", "ref", ".", "qualifier_after", ")", ";", "member", ":=", "(", "ref", ".",
  "first", ",", "ref", ".", "after", ")", ";"
] := by decide +kernel

theorem operation_8 : expectedTokens "if Ref.After = 0 or else Head_Hidden (Text, Context, Catalog, Prefix, Packages.No_Name) then return No_Protected_Reference; elsif Catalog.Role = Main_Unit then if" = [
  "if", "ref", ".", "after", "=", "0", "or", "else", "head_hidden", "(", "text", ",", "context", ",",
  "catalog", ",", "prefix", ",", "packages", ".", "no_name", ")", "then", "return", "no_protected_reference", ";", "elsif", "catalog",
  ".", "role", "=", "main_unit", "then", "if"
] := by decide +kernel

theorem operation_9 : expectedTokens "then return No_Protected_Reference; end if; Member.First := Skip_At (Text, Take_Token (Text, Ref.After, Dot)); Member.After := Name_After (Text, Member.First); elsif" = [
  "then", "return", "no_protected_reference", ";", "end", "if", ";", "member", ".", "first", ":=", "skip_at", "(", "text",
  ",", "take_token", "(", "text", ",", "ref", ".", "after", ",", "dot", ")", ")", ";", "member",
  ".", "after", ":=", "name_after", "(", "text", ",", "member", ".", "first", ")", ";", "elsif"
] := by decide +kernel

theorem operation_10 : expectedTokens "then return No_Protected_Reference; end if; if Member.After <= Position then return No_Protected_Reference; end if; for I in 1 .. Packages.Routine_Count_Type'Min (" = [
  "then", "return", "no_protected_reference", ";", "end", "if", ";", "if", "member", ".", "after", "<=", "position", "then",
  "return", "no_protected_reference", ";", "end", "if", ";", "for", "i", "in", "1", "..", "packages", ".", "routine_count_type",
  "'", "min", "("
] := by decide +kernel

theorem operation_11 : expectedTokens ") loop if Catalog.Library_Info.Routines (I).Kind = Kind and then Packages.Same_Name (Text, Member, Catalog.Library_Info.Routines (I).Spec_Name) then return (I, Member.After); end if; end loop; return No_Protected_Reference; end Protected_Operation_At;" = [
  ")", "loop", "if", "catalog", ".", "library_info", ".", "routines", "(", "i", ")", ".", "kind", "=",
  "kind", "and", "then", "packages", ".", "same_name", "(", "text", ",", "member", ",", "catalog", ".", "library_info",
  ".", "routines", "(", "i", ")", ".", "spec_name", ")", "then", "return", "(", "i", ",", "member",
  ".", "after", ")", ";", "end", "if", ";", "end", "loop", ";", "return", "no_protected_reference", ";", "end",
  "protected_operation_at", ";"
] := by decide +kernel

theorem operation_body : Native.reader.render = [
  "ref", ":", "scalar_expressions", ".", "name_reference", ";", "prefix", ",", "member", ":", "packages", ".", "name_span", ";",
  "begin", "if", "not", "catalog", ".", "allows_protected_calls", "or", "else", "catalog", ".", "role", "not", "in", "main_unit",
  "|", "package_routine", "or", "else", "catalog", ".", "library_info", ".", "protected_object", "=", "packages", ".", "no_name", "then",
  "return", "no_protected_reference", ";", "end", "if", ";", "ref", ":=", "scalar_expressions", ".", "read_reference", "(", "text", ",",
  "position", ")", ";", "prefix", ":=", "(", "ref", ".", "qualifier_first", ",", "ref", ".", "qualifier_after", ")",
  ";", "member", ":=", "(", "ref", ".", "first", ",", "ref", ".", "after", ")", ";", "if",
  "ref", ".", "after", "=", "0", "or", "else", "head_hidden", "(", "text", ",", "context", ",", "catalog",
  ",", "prefix", ",", "packages", ".", "no_name", ")", "then", "return", "no_protected_reference", ";", "elsif", "catalog", ".",
  "role", "=", "main_unit", "then", "if", "not", "packages", ".", "same_name", "(", "text", ",", "prefix", ",",
  "(", "catalog", ".", "library_info", ".", "name_first", ",", "catalog", ".", "library_info", ".", "name_after", ")", ")",
  "or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "member", ",", "catalog", ".", "library_info",
  ".", "protected_object", ")", "then", "return", "no_protected_reference", ";", "end", "if", ";", "member", ".", "first", ":=",
  "skip_at", "(", "text", ",", "take_token", "(", "text", ",", "ref", ".", "after", ",", "dot", ")",
  ")", ";", "member", ".", "after", ":=", "name_after", "(", "text", ",", "member", ".", "first", ")",
  ";", "elsif", "not", "packages", ".", "same_name", "(", "text", ",", "prefix", ",", "catalog", ".", "library_info",
  ".", "protected_object", ")", "then", "return", "no_protected_reference", ";", "end", "if", ";", "if", "member", ".", "after",
  "<=", "position", "then", "return", "no_protected_reference", ";", "end", "if", ";", "for", "i", "in", "1", "..",
  "packages", ".", "routine_count_type", "'", "min", "(", "catalog", ".", "library_info", ".", "completed", ",", "catalog", ".",
  "library_info", ".", "protected_routine_count", ")", "loop", "if", "catalog", ".", "library_info", ".", "routines", "(", "i", ")",
  ".", "kind", "=", "kind", "and", "then", "packages", ".", "same_name", "(", "text", ",", "member", ",",
  "catalog", ".", "library_info", ".", "routines", "(", "i", ")", ".", "spec_name", ")", "then", "return", "(",
  "i", ",", "member", ".", "after", ")", ";", "end", "if", ";", "end", "loop", ";", "return",
  "no_protected_reference", ";", "end", "protected_operation_at", ";"
] := by
  simp only [Native.Reader.render, Native.reader, Native.NameTest.render, Native.NameExpr.render, Native.Limit.render, List.map_cons, List.map_nil, operation_0, operation_1, operation_2, operation_3, operation_4, operation_5, operation_6, operation_7, operation_8, operation_9, operation_10, operation_11]
  decide +kernel

theorem getter_0 : expectedTokens "return Resolve_Function (Text, Context, Catalog, Position, Mask);" = [
  "return", "resolve_function", "(", "text", ",", "context", ",", "catalog", ",", "position", ",", "mask", ")", ";"
] := by decide +kernel

theorem getter_1 : expectedTokens "Ref := Protected_Operation_At (Text, Context, Catalog, Position, Packages.Function_Routine); return (if Ref.Id = 0 then No_Function_Head else (Library_Function, Ref.After, Ref.Id));" = [
  "ref", ":=", "protected_operation_at", "(", "text", ",", "context", ",", "catalog", ",", "position", ",", "packages", ".",
  "function_routine", ")", ";", "return", "(", "if", "ref", ".", "id", "=", "0", "then", "no_function_head", "else",
  "(", "library_function", ",", "ref", ".", "after", ",", "ref", ".", "id", ")", ")", ";"
] := by decide +kernel

theorem getter_2 : expectedTokens "Ref : Protected_Reference; begin if not Protected_Getter then" = [
  "ref", ":", "protected_reference", ";", "begin", "if", "not", "protected_getter", "then"
] := by decide +kernel

theorem getter_3 : expectedTokens "end if;" = [
  "end", "if", ";"
] := by decide +kernel

theorem getter_4 : expectedTokens "end Call_Function_Head;" = [
  "end", "call_function_head", ";"
] := by decide +kernel

theorem getter_body : GetterHead.implementation.render = [
  "ref", ":", "protected_reference", ";", "begin", "if", "not", "protected_getter", "then", "return", "resolve_function", "(", "text", ",",
  "context", ",", "catalog", ",", "position", ",", "mask", ")", ";", "end", "if", ";", "ref", ":=",
  "protected_operation_at", "(", "text", ",", "context", ",", "catalog", ",", "position", ",", "packages", ".", "function_routine", ")",
  ";", "return", "(", "if", "ref", ".", "id", "=", "0", "then", "no_function_head", "else", "(", "library_function",
  ",", "ref", ".", "after", ",", "ref", ".", "id", ")", ")", ";", "end", "call_function_head", ";"
] := by
  simp only [GetterHead.Body.render, GetterHead.implementation, GetterHead.Selector.render, getter_0, getter_1, getter_2, getter_3, getter_4]
  decide +kernel


end Silver.Packages.ProtectedObjects.Resolution.TokenWitnesses
