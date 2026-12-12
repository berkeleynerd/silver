module

public import Silver.ProtectedApplicationBasic
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ApplicationBasic.Tokens
open SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

private theorem lex0 : expectedTokens "not Context.Scalar_Names.Items (Scalar).Mutable" = [
  "not", "context", ".", "scalar_names", ".", "items", "(", "scalar", ")", ".", "mutable"
] := by decide +kernel

private theorem lex1 : expectedTokens "Scalars.Is_Empty (Value.Bounds)" = [
  "scalars", ".", "is_empty", "(", "value", ".", "bounds", ")"
] := by decide +kernel

private theorem lex2 : expectedTokens "not Included (Value.Bounds, Context.Scalar_Names.Items (Scalar).Declared_Bounds)" = [
  "not", "included", "(", "value", ".", "bounds", ",", "context", ".", "scalar_names", ".", "items", "(", "scalar", ")", ".",
  "declared_bounds", ")"
] := by decide +kernel

private theorem lex3 : expectedTokens "not Context.Boolean_Names.Items (Flag).Mutable" = [
  "not", "context", ".", "boolean_names", ".", "items", "(", "flag", ")", ".", "mutable"
] := by decide +kernel

private theorem lex4 : expectedTokens "Result.Scan.Position := Take_Token (Text, Value.After, Semicolon);" = [
  "result", ".", "scan", ".", "position", ":=", "take_token", "(", "text", ",", "value", ".", "after", ",", "semicolon", ")",
  ";"
] := by decide +kernel

private theorem lex5 : expectedTokens "Result.Scan.Reads := Scalar_Expressions.Union_Reads (Input.Scan.Reads, Value.Reads);" = [
  "result", ".", "scan", ".", "reads", ":=", "scalar_expressions", ".", "union_reads", "(", "input", ".", "scan", ".", "reads", ",",
  "value", ".", "reads", ")", ";"
] := by decide +kernel

private theorem lex6 : expectedTokens "Result.Scan.Writes := Packages.Union (Input.Scan.Writes," = [
  "result", ".", "scan", ".", "writes", ":=", "packages", ".", "union", "(", "input", ".", "scan", ".", "writes", ","
] := by decide +kernel

private theorem lex7 : expectedTokens "Binding_Read (Catalog, No_Watched_Object, Definition, Kind, False).State_Reads);" = [
  "binding_read", "(", "catalog", ",", "no_watched_object", ",", "definition", ",", "kind", ",", "false", ")", ".", "state_reads", ")", ";"
] := by decide +kernel

private theorem lex8 : expectedTokens "Result.Scan.Assigned := True;" = [
  "result", ".", "scan", ".", "assigned", ":=", "true", ";"
] := by decide +kernel

private theorem lex9 : expectedTokens "Result.Acquires_Protected := True;" = [
  "result", ".", "acquires_protected", ":=", "true", ";"
] := by decide +kernel

private theorem lex10 : expectedTokens "then return Invalid_Application (Input); end if;" = [
  "then", "return", "invalid_application", "(", "input", ")", ";", "end", "if", ";"
] := by decide +kernel

private theorem lex11 : expectedTokens "if Scalar /= 0 then if" = [
  "if", "scalar", "/=", "0", "then", "if"
] := by decide +kernel

private theorem lex12 : expectedTokens "Definition := (Context.Scalar_Names.Items (Scalar).First, Context.Scalar_Names.Items (Scalar).After);" = [
  "definition", ":=", "(", "context", ".", "scalar_names", ".", "items", "(", "scalar", ")", ".", "first", ",", "context", ".",
  "scalar_names", ".", "items", "(", "scalar", ")", ".", "after", ")", ";"
] := by decide +kernel

private theorem lex13 : expectedTokens "Result.Scan.Facts.Values (Scalar) := Value.Bounds; else if" = [
  "result", ".", "scan", ".", "facts", ".", "values", "(", "scalar", ")", ":=", "value", ".", "bounds", ";", "else",
  "if"
] := by decide +kernel

private theorem lex14 : expectedTokens "Definition := (Context.Boolean_Names.Items (Flag).First, Context.Boolean_Names.Items (Flag).After); end if;" = [
  "definition", ":=", "(", "context", ".", "boolean_names", ".", "items", "(", "flag", ")", ".", "first", ",", "context", ".",
  "boolean_names", ".", "items", "(", "flag", ")", ".", "after", ")", ";", "end", "if", ";"
] := by decide +kernel

private theorem lex15 : expectedTokens "if Result.Scan.Position <= Input.Scan.Position or else not Valid_Body (Text, Context, Result.Scan)" = [
  "if", "result", ".", "scan", ".", "position", "<=", "input", ".", "scan", ".", "position", "or", "else", "not", "valid_body",
  "(", "text", ",", "context", ",", "result", ".", "scan", ")"
] := by decide +kernel

private theorem lex16 : expectedTokens "return Result;" = [
  "return", "result", ";"
] := by decide +kernel

private theorem lex17 : expectedTokens "Result.Scan := Procedure_Call (Text, Context, Input.Scan, Catalog, Procedure_Catalog, Head);" = [
  "result", ".", "scan", ":=", "procedure_call", "(", "text", ",", "context", ",", "input", ".", "scan", ",", "catalog", ",",
  "procedure_catalog", ",", "head", ")", ";"
] := by decide +kernel

private theorem lex18 : expectedTokens "Result.Scan := Body_Token (Text, Context, Result.Scan, Semicolon);" = [
  "result", ".", "scan", ":=", "body_token", "(", "text", ",", "context", ",", "result", ".", "scan", ",", "semicolon", ")",
  ";"
] := by decide +kernel

private theorem lex19 : expectedTokens "if Result.Scan.Position <= Input.Scan.Position" = [
  "if", "result", ".", "scan", ".", "position", "<=", "input", ".", "scan", ".", "position"
] := by decide +kernel

private theorem lex20 : expectedTokens "Result.Scan := Basic_Body (Text, Context, Input.Scan, Catalog," = [
  "result", ".", "scan", ":=", "basic_body", "(", "text", ",", "context", ",", "input", ".", "scan", ",", "catalog", ","
] := by decide +kernel

private theorem lex21 : expectedTokens "Procedure_Catalog, Input.Allow_Procedure_Calls); return Result;" = [
  "procedure_catalog", ",", "input", ".", "allow_procedure_calls", ")", ";", "return", "result", ";"
] := by decide +kernel

private theorem lex22 : expectedTokens "Result : Application_Scan (Input.Count) := Input; First, After, RHS : Literal_Position;" = [
  "result", ":", "application_scan", "(", "input", ".", "count", ")", ":=", "input", ";", "first", ",", "after", ",", "rhs",
  ":", "literal_position", ";"
] := by decide +kernel

private theorem lex23 : expectedTokens "Scalar : Scalar_Expressions.Binding_Count; Flag : Boolean_Count; Definition : Packages.Name_Span;" = [
  "scalar", ":", "scalar_expressions", ".", "binding_count", ";", "flag", ":", "boolean_count", ";", "definition", ":", "packages", ".", "name_span", ";"
] := by decide +kernel

private theorem lex24 : expectedTokens "Kind : Functions.Scalar_Kind; Value : Scalar_Expressions.Expression_Result; Head : Procedure_Head; begin" = [
  "kind", ":", "functions", ".", "scalar_kind", ";", "value", ":", "scalar_expressions", ".", "expression_result", ";", "head", ":", "procedure_head", ";",
  "begin"
] := by decide +kernel

private theorem lex25 : expectedTokens "if Catalog.Allows_Protected_Calls and then Catalog.Library_Info.Protected_Object /= Packages.No_Name then" = [
  "if", "catalog", ".", "allows_protected_calls", "and", "then", "catalog", ".", "library_info", ".", "protected_object", "/=", "packages", ".", "no_name", "then"
] := by decide +kernel

private theorem lex26 : expectedTokens "First := Skip_At (Text, Input.Scan.Position); After := Name_After (Text, First); RHS := Take_Token (Text, After, Assignment);" = [
  "first", ":=", "skip_at", "(", "text", ",", "input", ".", "scan", ".", "position", ")", ";", "after", ":=", "name_after",
  "(", "text", ",", "first", ")", ";", "rhs", ":=", "take_token", "(", "text", ",", "after", ",", "assignment", ")",
  ";"
] := by decide +kernel

private theorem lex27 : expectedTokens "if RHS /= 0 then Scalar := Scalar_Target (Text, Context, Input.Scan.Position);" = [
  "if", "rhs", "/=", "0", "then", "scalar", ":=", "scalar_target", "(", "text", ",", "context", ",", "input", ".", "scan",
  ".", "position", ")", ";"
] := by decide +kernel

private theorem lex28 : expectedTokens "Flag := Boolean_Target (Text, Context, Input.Scan.Position); if Scalar /= 0 or else Flag /= 0 then" = [
  "flag", ":=", "boolean_target", "(", "text", ",", "context", ",", "input", ".", "scan", ".", "position", ")", ";", "if",
  "scalar", "/=", "0", "or", "else", "flag", "/=", "0", "then"
] := by decide +kernel

private theorem lex29 : expectedTokens "Kind := (if Scalar /= 0 then Functions.Integer_Kind else Functions.Boolean_Kind);" = [
  "kind", ":=", "(", "if", "scalar", "/=", "0", "then", "functions", ".", "integer_kind", "else", "functions", ".", "boolean_kind", ")",
  ";"
] := by decide +kernel

private theorem lex30 : expectedTokens "Value := Read_User_Call (Text, Context, RHS, Input.Scan.Facts, Catalog, Kind, Ordinary_Input," = [
  "value", ":=", "read_user_call", "(", "text", ",", "context", ",", "rhs", ",", "input", ".", "scan", ".", "facts", ",",
  "catalog", ",", "kind", ",", "ordinary_input", ","
] := by decide +kernel

private theorem lex31 : expectedTokens "Array_Bindings.Empty_Values, Protected_Getter => True); if Value.After /= 0 then" = [
  "array_bindings", ".", "empty_values", ",", "protected_getter", "=>", "true", ")", ";", "if", "value", ".", "after", "/=", "0", "then"
] := by decide +kernel

private theorem lex32 : expectedTokens "end if; end if; elsif Input.Allow_Procedure_Calls then" = [
  "end", "if", ";", "end", "if", ";", "elsif", "input", ".", "allow_procedure_calls", "then"
] := by decide +kernel

private theorem lex33 : expectedTokens "Head := Resolve_Procedure (Text, Context, Catalog, Procedure_Catalog, Input.Scan.Position);" = [
  "head", ":=", "resolve_procedure", "(", "text", ",", "context", ",", "catalog", ",", "procedure_catalog", ",", "input", ".", "scan", ".",
  "position", ")", ";"
] := by decide +kernel

private theorem lex34 : expectedTokens "if Head.Origin = Library_Procedure and then (Head.Library_Id <= Catalog.Library_Info.Protected_Routine_Count" = [
  "if", "head", ".", "origin", "=", "library_procedure", "and", "then", "(", "head", ".", "library_id", "<=", "catalog", ".", "library_info",
  ".", "protected_routine_count"
] := by decide +kernel

private theorem lex35 : expectedTokens "or else Catalog.Library_Info.Routines (Head.Library_Id).Acquires_Protected) then" = [
  "or", "else", "catalog", ".", "library_info", ".", "routines", "(", "head", ".", "library_id", ")", ".", "acquires_protected", ")", "then"
] := by decide +kernel

private theorem lex36 : expectedTokens "end if; end if; end if;" = [
  "end", "if", ";", "end", "if", ";", "end", "if", ";"
] := by decide +kernel

private theorem lex37 : expectedTokens "end Application_Basic;" = [
  "end", "application_basic", ";"
] := by decide +kernel

private theorem lex38 : expectedTokens "(Text : String; Context : Body_Context; Input : Application_Scan; Catalog : Function_Catalog;" = [
  "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "input", ":", "application_scan", ";", "catalog", ":", "function_catalog",
  ";"
] := by decide +kernel

private theorem lex39 : expectedTokens "Procedure_Catalog : Procedures.Metadata) return Application_Scan" = [
  "procedure_catalog", ":", "procedures", ".", "metadata", ")", "return", "application_scan"
] := by decide +kernel

private theorem lex40 : expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length" = [
  "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'",
  "length", "in", "1", "..", "max_source_length"
] := by decide +kernel

private theorem lex41 : expectedTokens "and then Valid_Context (Text, Context) and then Valid_Body (Text, Context, Input.Scan)" = [
  "and", "then", "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_body", "(", "text", ",", "context", ",",
  "input", ".", "scan", ")"
] := by decide +kernel

private theorem lex42 : expectedTokens "and then Valid_Function_Catalog (Text, Catalog) and then Procedures.Valid_Metadata (Text, Procedure_Catalog)," = [
  "and", "then", "valid_function_catalog", "(", "text", ",", "catalog", ")", "and", "then", "procedures", ".", "valid_metadata", "(", "text", ",",
  "procedure_catalog", ")", ","
] := by decide +kernel

private theorem lex43 : expectedTokens "Post => Application_Basic'Result.Count = Input.Count" = [
  "post", "=>", "application_basic", "'", "result", ".", "count", "=", "input", ".", "count"
] := by decide +kernel

private theorem lex44 : expectedTokens "and then Application_Basic'Result.Allow_Procedure_Calls = Input.Allow_Procedure_Calls" = [
  "and", "then", "application_basic", "'", "result", ".", "allow_procedure_calls", "=", "input", ".", "allow_procedure_calls"
] := by decide +kernel

private theorem lex45 : expectedTokens "and then Valid_Body (Text, Context, Application_Basic'Result.Scan)" = [
  "and", "then", "valid_body", "(", "text", ",", "context", ",", "application_basic", "'", "result", ".", "scan", ")"
] := by decide +kernel

private theorem lex46 : expectedTokens "and then (Application_Basic'Result.Scan.Position = 0 or else" = [
  "and", "then", "(", "application_basic", "'", "result", ".", "scan", ".", "position", "=", "0", "or", "else"
] := by decide +kernel

private theorem lex47 : expectedTokens "Application_Basic'Result.Scan.Position > Input.Scan.Position)" = [
  "application_basic", "'", "result", ".", "scan", ".", "position", ">", "input", ".", "scan", ".", "position", ")"
] := by decide +kernel

def header : List String := [
  "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "input", ":", "application_scan", ";", "catalog", ":", "function_catalog",
  ";", "procedure_catalog", ":", "procedures", ".", "metadata", ")", "return", "application_scan", "with", "global", "=>", "null", ",", "pre", "=>",
  "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then",
  "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_body", "(", "text", ",", "context", ",", "input", ".",
  "scan", ")", "and", "then", "valid_function_catalog", "(", "text", ",", "catalog", ")", "and", "then", "procedures", ".", "valid_metadata", "(",
  "text", ",", "procedure_catalog", ")", ",", "post", "=>", "application_basic", "'", "result", ".", "count", "=", "input", ".", "count",
  "and", "then", "application_basic", "'", "result", ".", "allow_procedure_calls", "=", "input", ".", "allow_procedure_calls", "and", "then", "valid_body", "(", "text",
  ",", "context", ",", "application_basic", "'", "result", ".", "scan", ")", "and", "then", "(", "application_basic", "'", "result", ".",
  "scan", ".", "position", "=", "0", "or", "else", "application_basic", "'", "result", ".", "scan", ".", "position", ">", "input",
  ".", "scan", ".", "position", ")"
]

def body : List String := [
  "result", ":", "application_scan", "(", "input", ".", "count", ")", ":=", "input", ";", "first", ",", "after", ",", "rhs",
  ":", "literal_position", ";", "scalar", ":", "scalar_expressions", ".", "binding_count", ";", "flag", ":", "boolean_count", ";", "definition", ":", "packages",
  ".", "name_span", ";", "kind", ":", "functions", ".", "scalar_kind", ";", "value", ":", "scalar_expressions", ".", "expression_result", ";", "head",
  ":", "procedure_head", ";", "begin", "if", "catalog", ".", "allows_protected_calls", "and", "then", "catalog", ".", "library_info", ".", "protected_object", "/=",
  "packages", ".", "no_name", "then", "first", ":=", "skip_at", "(", "text", ",", "input", ".", "scan", ".", "position", ")",
  ";", "after", ":=", "name_after", "(", "text", ",", "first", ")", ";", "rhs", ":=", "take_token", "(", "text", ",",
  "after", ",", "assignment", ")", ";", "if", "rhs", "/=", "0", "then", "scalar", ":=", "scalar_target", "(", "text", ",",
  "context", ",", "input", ".", "scan", ".", "position", ")", ";", "flag", ":=", "boolean_target", "(", "text", ",", "context",
  ",", "input", ".", "scan", ".", "position", ")", ";", "if", "scalar", "/=", "0", "or", "else", "flag", "/=",
  "0", "then", "kind", ":=", "(", "if", "scalar", "/=", "0", "then", "functions", ".", "integer_kind", "else", "functions", ".",
  "boolean_kind", ")", ";", "value", ":=", "read_user_call", "(", "text", ",", "context", ",", "rhs", ",", "input", ".", "scan",
  ".", "facts", ",", "catalog", ",", "kind", ",", "ordinary_input", ",", "array_bindings", ".", "empty_values", ",", "protected_getter", "=>", "true",
  ")", ";", "if", "value", ".", "after", "/=", "0", "then", "if", "scalar", "/=", "0", "then", "if", "not",
  "context", ".", "scalar_names", ".", "items", "(", "scalar", ")", ".", "mutable", "or", "else", "scalars", ".", "is_empty", "(",
  "value", ".", "bounds", ")", "or", "else", "not", "included", "(", "value", ".", "bounds", ",", "context", ".", "scalar_names",
  ".", "items", "(", "scalar", ")", ".", "declared_bounds", ")", "then", "return", "invalid_application", "(", "input", ")", ";", "end",
  "if", ";", "definition", ":=", "(", "context", ".", "scalar_names", ".", "items", "(", "scalar", ")", ".", "first", ",",
  "context", ".", "scalar_names", ".", "items", "(", "scalar", ")", ".", "after", ")", ";", "result", ".", "scan", ".",
  "facts", ".", "values", "(", "scalar", ")", ":=", "value", ".", "bounds", ";", "else", "if", "not", "context", ".",
  "boolean_names", ".", "items", "(", "flag", ")", ".", "mutable", "then", "return", "invalid_application", "(", "input", ")", ";", "end",
  "if", ";", "definition", ":=", "(", "context", ".", "boolean_names", ".", "items", "(", "flag", ")", ".", "first", ",",
  "context", ".", "boolean_names", ".", "items", "(", "flag", ")", ".", "after", ")", ";", "end", "if", ";", "result",
  ".", "scan", ".", "position", ":=", "take_token", "(", "text", ",", "value", ".", "after", ",", "semicolon", ")", ";",
  "result", ".", "scan", ".", "reads", ":=", "scalar_expressions", ".", "union_reads", "(", "input", ".", "scan", ".", "reads", ",",
  "value", ".", "reads", ")", ";", "result", ".", "scan", ".", "writes", ":=", "packages", ".", "union", "(", "input",
  ".", "scan", ".", "writes", ",", "binding_read", "(", "catalog", ",", "no_watched_object", ",", "definition", ",", "kind", ",", "false",
  ")", ".", "state_reads", ")", ";", "result", ".", "scan", ".", "assigned", ":=", "true", ";", "result", ".", "acquires_protected",
  ":=", "true", ";", "if", "result", ".", "scan", ".", "position", "<=", "input", ".", "scan", ".", "position", "or",
  "else", "not", "valid_body", "(", "text", ",", "context", ",", "result", ".", "scan", ")", "then", "return", "invalid_application", "(",
  "input", ")", ";", "end", "if", ";", "return", "result", ";", "end", "if", ";", "end", "if", ";", "elsif",
  "input", ".", "allow_procedure_calls", "then", "head", ":=", "resolve_procedure", "(", "text", ",", "context", ",", "catalog", ",", "procedure_catalog", ",",
  "input", ".", "scan", ".", "position", ")", ";", "if", "head", ".", "origin", "=", "library_procedure", "and", "then", "(",
  "head", ".", "library_id", "<=", "catalog", ".", "library_info", ".", "protected_routine_count", "or", "else", "catalog", ".", "library_info", ".", "routines",
  "(", "head", ".", "library_id", ")", ".", "acquires_protected", ")", "then", "result", ".", "scan", ":=", "procedure_call", "(", "text",
  ",", "context", ",", "input", ".", "scan", ",", "catalog", ",", "procedure_catalog", ",", "head", ")", ";", "result", ".",
  "scan", ":=", "body_token", "(", "text", ",", "context", ",", "result", ".", "scan", ",", "semicolon", ")", ";", "result",
  ".", "acquires_protected", ":=", "true", ";", "if", "result", ".", "scan", ".", "position", "<=", "input", ".", "scan", ".",
  "position", "then", "return", "invalid_application", "(", "input", ")", ";", "end", "if", ";", "return", "result", ";", "end", "if",
  ";", "end", "if", ";", "end", "if", ";", "result", ".", "scan", ":=", "basic_body", "(", "text", ",", "context",
  ",", "input", ".", "scan", ",", "catalog", ",", "procedure_catalog", ",", "input", ".", "allow_procedure_calls", ")", ";", "return", "result",
  ";", "end", "application_basic", ";"
]

theorem rendered_header : signature ++ contract = header := by
  simp only [signature, contract, lex38, lex39, lex40, lex41, lex42, lex43, lex44, lex45, lex46, lex47]
  decide +kernel

theorem rendered_body : implementation.render = body := by
  simp only [implementation, Body.render, Getter.render, GetterTest.render, GetterField.render,
    Procedure.render, ProcedureField.render, Fallback.render, getter, procedure, declarations, invalidTokens,
    List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, lex0, lex1, lex2, lex3, lex4, lex5, lex6, lex7, lex8, lex9, lex10, lex11, lex12, lex13, lex14, lex15, lex16, lex17, lex18, lex19, lex20, lex21, lex22, lex23, lex24, lex25, lex26, lex27, lex28, lex29, lex30, lex31, lex32, lex33, lex34, lex35, lex36, lex37]
  decide +kernel

end Silver.Packages.ProtectedObjects.ApplicationBasic.Tokens
