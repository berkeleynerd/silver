module

public import Silver.ProtectedGetterHead
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Resolution.TokenWitnesses
open SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem operation_12 : expectedTokens "(Text : String; Context : Body_Context; Catalog : Function_Catalog; Position : Literal_Position; Kind : Packages.Routine_Kind) return Protected_Reference" = [
  "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "catalog", ":", "function_catalog", ";", "position",
  ":", "literal_position", ";", "kind", ":", "packages", ".", "routine_kind", ")", "return", "protected_reference"
] := by decide +kernel

theorem operation_13 : expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)," = [
  "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then",
  "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last",
  "+", "1", "and", "then", "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_function_catalog", "(",
  "text", ",", "catalog", ")", ","
] := by decide +kernel

theorem operation_14 : expectedTokens "Post => (if Protected_Operation_At'Result.Id = 0 then Protected_Operation_At'Result = No_Protected_Reference else Catalog.Allows_Protected_Calls and then Catalog.Role in Main_Unit | Package_Routine and then Protected_Operation_At'Result.Id <= Catalog.Library_Info.Completed and then Protected_Operation_At'Result.Id <= Catalog.Library_Info.Protected_Routine_Count and then Catalog.Library_Info.Routines (Protected_Operation_At'Result.Id).Kind = Kind and then Protected_Operation_At'Result.After in Position + 1 .. Text'Last + 1)" = [
  "post", "=>", "(", "if", "protected_operation_at", "'", "result", ".", "id", "=", "0", "then", "protected_operation_at", "'",
  "result", "=", "no_protected_reference", "else", "catalog", ".", "allows_protected_calls", "and", "then", "catalog", ".", "role", "in", "main_unit",
  "|", "package_routine", "and", "then", "protected_operation_at", "'", "result", ".", "id", "<=", "catalog", ".", "library_info", ".",
  "completed", "and", "then", "protected_operation_at", "'", "result", ".", "id", "<=", "catalog", ".", "library_info", ".", "protected_routine_count",
  "and", "then", "catalog", ".", "library_info", ".", "routines", "(", "protected_operation_at", "'", "result", ".", "id", ")",
  ".", "kind", "=", "kind", "and", "then", "protected_operation_at", "'", "result", ".", "after", "in", "position", "+",
  "1", "..", "text", "'", "last", "+", "1", ")"
] := by decide +kernel

theorem operation_header : Native.bodyHeader ++ Native.precondition ++ Native.postcondition = [
  "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "catalog", ":", "function_catalog", ";", "position",
  ":", "literal_position", ";", "kind", ":", "packages", ".", "routine_kind", ")", "return", "protected_reference", "with", "global", "=>",
  "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length",
  "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last", "+", "1", "and",
  "then", "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_function_catalog", "(", "text", ",", "catalog",
  ")", ",", "post", "=>", "(", "if", "protected_operation_at", "'", "result", ".", "id", "=", "0", "then",
  "protected_operation_at", "'", "result", "=", "no_protected_reference", "else", "catalog", ".", "allows_protected_calls", "and", "then", "catalog", ".", "role",
  "in", "main_unit", "|", "package_routine", "and", "then", "protected_operation_at", "'", "result", ".", "id", "<=", "catalog", ".",
  "library_info", ".", "completed", "and", "then", "protected_operation_at", "'", "result", ".", "id", "<=", "catalog", ".", "library_info",
  ".", "protected_routine_count", "and", "then", "catalog", ".", "library_info", ".", "routines", "(", "protected_operation_at", "'", "result", ".",
  "id", ")", ".", "kind", "=", "kind", "and", "then", "protected_operation_at", "'", "result", ".", "after", "in",
  "position", "+", "1", "..", "text", "'", "last", "+", "1", ")"
] := by
  simp only [Native.bodyHeader, Native.precondition, Native.postcondition, operation_12, operation_13, operation_14]
  decide +kernel

theorem getter_5 : expectedTokens "(Text : String; Context : Body_Context; Catalog : Function_Catalog; Position : Literal_Position; Mask : Packages.Name_Span; Protected_Getter : Boolean) return Function_Head" = [
  "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "catalog", ":", "function_catalog", ";", "position",
  ":", "literal_position", ";", "mask", ":", "packages", ".", "name_span", ";", "protected_getter", ":", "boolean", ")", "return",
  "function_head"
] := by decide +kernel

theorem getter_6 : expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1 and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog), Post => (if Call_Function_Head'Result.Origin = No_Function then Call_Function_Head'Result.After = 0 else Valid_Function_Head (Catalog, Call_Function_Head'Result) and then Call_Function_Head'Result.After in Position + 1 .. Text'Last + 1) and then (if not Protected_Getter then Call_Function_Head'Result = Resolve_Function (Text, Context, Catalog, Position, Mask))" = [
  "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then",
  "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last",
  "+", "1", "and", "then", "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_function_catalog", "(",
  "text", ",", "catalog", ")", ",", "post", "=>", "(", "if", "call_function_head", "'", "result", ".", "origin",
  "=", "no_function", "then", "call_function_head", "'", "result", ".", "after", "=", "0", "else", "valid_function_head", "(", "catalog",
  ",", "call_function_head", "'", "result", ")", "and", "then", "call_function_head", "'", "result", ".", "after", "in", "position",
  "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "if", "not",
  "protected_getter", "then", "call_function_head", "'", "result", "=", "resolve_function", "(", "text", ",", "context", ",", "catalog", ",",
  "position", ",", "mask", ")", ")"
] := by decide +kernel

theorem getter_header : GetterHead.signature ++ GetterHead.contract = [
  "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "catalog", ":", "function_catalog", ";", "position",
  ":", "literal_position", ";", "mask", ":", "packages", ".", "name_span", ";", "protected_getter", ":", "boolean", ")", "return",
  "function_head", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and",
  "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'",
  "last", "+", "1", "and", "then", "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_function_catalog",
  "(", "text", ",", "catalog", ")", ",", "post", "=>", "(", "if", "call_function_head", "'", "result", ".",
  "origin", "=", "no_function", "then", "call_function_head", "'", "result", ".", "after", "=", "0", "else", "valid_function_head", "(",
  "catalog", ",", "call_function_head", "'", "result", ")", "and", "then", "call_function_head", "'", "result", ".", "after", "in",
  "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", "and", "then", "(", "if",
  "not", "protected_getter", "then", "call_function_head", "'", "result", "=", "resolve_function", "(", "text", ",", "context", ",", "catalog",
  ",", "position", ",", "mask", ")", ")"
] := by
  simp only [GetterHead.signature, GetterHead.contract, getter_5, getter_6]
  decide +kernel


end Silver.Packages.ProtectedObjects.Resolution.TokenWitnesses
