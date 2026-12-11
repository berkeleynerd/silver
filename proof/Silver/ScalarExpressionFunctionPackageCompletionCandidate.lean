module

public import Silver.ScalarExpressionFunctionPackageNativeSource
import all Init.Data.Repr

@[expose] public section
namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative.Candidate
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/- The complete Package_Completion_At procedure, including its contract.
   Ada fragment SHA256 d4fb154691a81d77553391d8ab0eaefbbf935d3cb86f0354cbd86f4aab5d9515. -/
def tokens : List String := [
  "procedure", "package_completion_at", "(", "text", ":", "string", ";", "globals", ":", "in", "out", "parser_state", ";", "info", ":", "in",
  "out", "packages", ".", "metadata", ")", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=",
  "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",",
  "globals", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "globals", ")", "and", "then", "(", "globals", ".",
  "position", "=", "0", "or", "else", "(", "globals", ".", "position", ">", "globals", ".", "position", "'", "old", "and",
  "then", "info", ".", "completed", ">", "info", ".", "completed", "'", "old", ")", ")", "is", "original", ":", "constant",
  "literal_position", ":=", "globals", ".", "position", ";", "header", ",", "frame", ":", "parser_state", ";", "item", ":", "packages", ".",
  "routine", ";", "object", ":", "package_object_result", ";", "reads", ":", "packages", ".", "state_set", ":=", "packages", ".", "empty_state_set", ";",
  "formal", ":", "packages", ".", "formal", ";", "mark", ":", "package_type_result", ";", "index", ":", "packages", ".", "routine_count_type", ";",
  "first", ",", "last", ",", "value_first", ",", "value_after", ",", "following", ",", "before", ":", "literal_position", ";", "initialized", ":",
  "boolean", ":=", "false", ";", "begin", "if", "info", ".", "completed", ">=", "info", ".", "routine_count", "then", "globals", ":=",
  "invalid_state", ";", "return", ";", "end", "if", ";", "index", ":=", "info", ".", "completed", "+", "1", ";", "package_signature_at",
  "(", "text", ",", "globals", ",", "info", ",", "true", ",", "header", ")", ";", "if", "header", ".", "position",
  "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "item", ":=", "info", ".",
  "routines", "(", "index", ")", ";", "if", "item", ".", "count", ">", "0", "and", "then", "(", "item", ".",
  "formal_first", "=", "0", "or", "else", "item", ".", "formal_first", ">", "info", ".", "parameter_count", "or", "else", "item", ".",
  "count", ">", "info", ".", "parameter_count", "-", "item", ".", "formal_first", "+", "1", ")", "then", "globals", ":=", "invalid_state",
  ";", "return", ";", "end", "if", ";", "frame", ":=", "routine_frame", "(", "text", ",", "globals", ",", "info", ",",
  "index", ",", "header", ".", "position", ")", ";", "if", "frame", ".", "position", "=", "0", "then", "globals", ":=",
  "invalid_state", ";", "return", ";", "end", "if", ";", "declare", "catalog", ":", "constant", "function_catalog", ":=", "package_catalog", "(", "frame",
  ",", "info", ",", "item", ")", ";", "begin", "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "and",
  "then", "take_token", "(", "text", ",", "frame", ".", "position", ",", "left_parenthesis", ")", "/=", "0", "then", "declare", "context",
  ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "false", ",", "false", ")", ")", "with",
  "delta", "declaration_count", "=>", "0", ")", ";", "value", ":", "constant", "input_result", ":=", "expression_body", "(", "text", ",", "context",
  ",", "frame", ".", "position", ",", "(", "0", ",", "item", ".", "result_kind", ",", "item", ".", "result_bounds", ",",
  "0", ")", ",", "catalog", ")", ";", "begin", "if", "value", ".", "after", "<=", "original", "then", "globals", ":=",
  "invalid_state", ";", "return", ";", "end", "if", ";", "following", ":=", "value", ".", "after", ";", "item", ".", "may_read",
  ":=", "value", ".", "reads", ".", "state_reads", ";", "item", ".", "may_write", ":=", "packages", ".", "empty_state_set", ";", "item",
  ".", "assigned", ":=", "false", ";", "end", ";", "else", "while", "take_token", "(", "text", ",", "frame", ".", "position",
  ",", "begin_keyword", ")", "=", "0", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "frame", ")", "and",
  "then", "frame", ".", "position", ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "frame", ".", "position",
  ")", ";", "before", ":=", "frame", ".", "position", ";", "first", ":=", "skip_at", "(", "text", ",", "frame", ".",
  "position", ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";", "if", "item", ".", "count",
  ">", "0", "and", "then", "(", "for", "some", "i", "in", "item", ".", "formal_first", "..", "item", ".", "formal_first",
  "+", "item", ".", "count", "-", "1", "=>", "packages", ".", "same_name", "(", "text", ",", "(", "first", ",",
  "last", ")", ",", "info", ".", "parameters", "(", "i", ")", ".", "body_name", ")", ")", "then", "globals", ":=",
  "invalid_state", ";", "return", ";", "end", "if", ";", "object", ":=", "package_object_at", "(", "text", ",", "frame", ",", "info",
  ",", "local", "=>", "true", ",", "catalog", "=>", "catalog", ")", ";", "if", "object", ".", "frame", ".", "position",
  "<=", "before", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "reads", ":=", "packages", ".",
  "union", "(", "reads", ",", "object", ".", "reads", ")", ";", "frame", ":=", "object", ".", "frame", ";", "end",
  "loop", ";", "frame", ".", "position", ":=", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")",
  ";", "if", "item", ".", "count", ">", "0", "then", "for", "i", "in", "item", ".", "formal_first", "..", "item",
  ".", "formal_first", "+", "item", ".", "count", "-", "1", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",",
  "frame", ")", "and", "then", "frame", ".", "position", ">", "0", ")", ";", "formal", ":=", "info", ".", "parameters",
  "(", "i", ")", ";", "if", "formal", ".", "mode", "=", "procedures", ".", "output", "then", "if", "not", "packages",
  ".", "valid_name", "(", "text", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "first", ":=", "skip_at", "(", "text", ",", "frame", ".", "position", ")", ";", "last", ":=",
  "name_after", "(", "text", ",", "first", ")", ";", "if", "not", "packages", ".", "same_name", "(", "text", ",", "(",
  "first", ",", "last", ")", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "value_first", ":=", "take_token", "(", "text", ",", "last", ",", "assignment", ")", ";", "declare", "context",
  ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "false", ",", "false", ")", ")", "with",
  "delta", "declaration_count", "=>", "0", ")", ";", "begin", "declare", "value", ":", "constant", "input_result", ":=", "read_function_input", "(", "text",
  ",", "context", ",", "value_first", ",", "initial_flow", "(", "context", ")", ",", "catalog", ",", "(", "formal", ".", "body_name",
  ".", "first", ",", "formal", ".", "body_name", ".", "after", ",", "formal", ".", "kind", ",", "formal", ".", "bounds",
  ",", "0", ")", ",", "ordinary_input", ",", "array_bindings", ".", "empty_values", ")", ";", "begin", "value_after", ":=", "value", ".",
  "after", ";", "reads", ":=", "packages", ".", "union", "(", "reads", ",", "value", ".", "reads", ".", "state_reads", ")",
  ";", "end", ";", "end", ";", "following", ":=", "take_token", "(", "text", ",", "value_after", ",", "semicolon", ")", ";",
  "if", "following", "<=", "frame", ".", "position", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";",
  "frame", ".", "position", ":=", "following", ";", "initialized", ":=", "true", ";", "end", "if", ";", "end", "loop", ";",
  "for", "i", "in", "item", ".", "formal_first", "..", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1",
  "loop", "formal", ":=", "info", ".", "parameters", "(", "i", ")", ";", "if", "formal", ".", "mode", "=", "procedures",
  ".", "output", "then", "if", "not", "packages", ".", "valid_name", "(", "text", ",", "formal", ".", "body_name", ")", "then",
  "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "mark", ":=", "(", "formal", ".", "body_type_name", ",",
  "formal", ".", "body_type_name", ".", "after", ",", "formal", ".", "kind", ",", "formal", ".", "bounds", ",", "formal", ".",
  "type_identity", ")", ";", "append_package_formal", "(", "frame", ",", "formal", ".", "body_name", ",", "mark", ",", "formal", ".", "mode",
  ")", ";", "if", "frame", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end",
  "if", ";", "end", "if", ";", "end", "loop", ";", "end", "if", ";", "if", "not", "valid_state", "(", "text",
  ",", "frame", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "declare", "context", ":",
  "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "initialized", ",", "false", ")", ",", "procedure_effects", "=>",
  "item", ".", "kind", "=", "packages", ".", "procedure_routine", ")", "with", "delta", "declaration_count", "=>", "0", ")", ";", "input",
  ":", "application_scan", ":=", "application_of", "(", "body_of", "(", "(", "frame", ",", "initialized", ",", "false", ")", ",", "procedure_effects",
  "=>", "item", ".", "kind", "=", "packages", ".", "procedure_routine", ")", ")", ";", "input_count", ":", "constant", "scalar_expressions", ".",
  "binding_count", ":=", "input", ".", "count", ";", "result", ":", "application_scan", "(", "input_count", ")", ";", "begin", "input", ".",
  "allow_procedure_calls", ":=", "item", ".", "kind", "=", "packages", ".", "procedure_routine", ";", "input", ".", "scan", ".", "reads", ".",
  "state_reads", ":=", "reads", ";", "result", ":=", "application_tail", "(", "text", ",", "context", ",", "input", ",", "(", "if",
  "item", ".", "kind", "=", "packages", ".", "function_routine", "then", "return_only", "else", "end_only", ")", ",", "item", ".", "kind",
  "=", "packages", ".", "procedure_routine", "and", "then", "not", "initialized", ",", "catalog", ",", "procedures", ".", "empty_metadata", ")", ";",
  "if", "result", ".", "scan", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end",
  "if", ";", "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "then", "declare", "value", ":", "constant", "input_result",
  ":=", "function_return", "(", "text", ",", "context", ",", "result", ".", "scan", ",", "(", "0", ",", "item", ".",
  "result_kind", ",", "item", ".", "result_bounds", ",", "0", ")", ",", "catalog", ")", ";", "begin", "value_after", ":=", "value",
  ".", "after", ";", "result", ".", "scan", ".", "reads", ":=", "scalar_expressions", ".", "union_reads", "(", "result", ".", "scan",
  ".", "reads", ",", "value", ".", "reads", ")", ";", "end", ";", "result", ".", "scan", ".", "position", ":=",
  "take_token", "(", "text", ",", "value_after", ",", "semicolon", ")", ";", "if", "result", ".", "scan", ".", "position", "=",
  "0", "or", "else", "result", ".", "scan", ".", "writes", "/=", "packages", ".", "empty_state_set", "then", "globals", ":=", "invalid_state",
  ";", "return", ";", "end", "if", ";", "end", "if", ";", "first", ":=", "skip_at", "(", "text", ",", "take_token",
  "(", "text", ",", "result", ".", "scan", ".", "position", ",", "end_keyword", ")", ")", ";", "last", ":=", "name_after",
  "(", "text", ",", "first", ")", ";", "following", ":=", "take_token", "(", "text", ",", "last", ",", "semicolon", ")",
  ";", "if", "following", "<=", "original", "or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first",
  ",", "last", ")", ",", "item", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end",
  "if", ";", "if", "item", ".", "kind", "=", "packages", ".", "procedure_routine", "then", "item", ".", "effects", ":=", "completed_effects",
  "(", "result", ".", "scan", ")", ";", "info", ".", "direct_uses", ":=", "names", ".", "union", "(", "info", ".",
  "direct_uses", ",", "item", ".", "effects", ".", "direct_uses", ")", ";", "end", "if", ";", "item", ".", "may_read", ":=",
  "result", ".", "scan", ".", "reads", ".", "state_reads", ";", "item", ".", "may_write", ":=", "result", ".", "scan", ".",
  "writes", ";", "item", ".", "assigned", ":=", "result", ".", "scan", ".", "assigned", ";", "end", ";", "end", "if",
  ";", "item", ".", "body_after", ":=", "following", ";", "info", ".", "routines", "(", "index", ")", ":=", "item", ";",
  "info", ".", "completed", ":=", "index", ";", "info", ".", "assigned", ":=", "info", ".", "assigned", "or", "item", ".",
  "assigned", ";", "globals", ".", "position", ":=", "following", ";", "end", ";", "end", "package_completion_at", ";"
]

private theorem initTokens : prefixTokens = [
  "original", ":", "constant", "literal_position", ":=", "globals", ".", "position", ";", "header", ",", "frame", ":", "parser_state", ";", "item",
  ":", "packages", ".", "routine", ";", "object", ":", "package_object_result", ";", "reads", ":", "packages", ".", "state_set", ":=", "packages",
  ".", "empty_state_set", ";", "formal", ":", "packages", ".", "formal", ";", "mark", ":", "package_type_result", ";", "index", ":", "packages",
  ".", "routine_count_type", ";", "first", ",", "last", ",", "value_first", ",", "value_after", ",", "following", ",", "before", ":", "literal_position",
  ";", "initialized", ":", "boolean", ":=", "false", ";", "begin", "if", "info", ".", "completed", ">=", "info", ".", "routine_count",
  "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "index", ":=", "info", ".", "completed", "+",
  "1", ";", "package_signature_at", "(", "text", ",", "globals", ",", "info", ",", "true", ",", "header", ")", ";", "if",
  "header", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "item",
  ":=", "info", ".", "routines", "(", "index", ")", ";", "if", "item", ".", "count", ">", "0", "and", "then",
  "(", "item", ".", "formal_first", "=", "0", "or", "else", "item", ".", "formal_first", ">", "info", ".", "parameter_count", "or",
  "else", "item", ".", "count", ">", "info", ".", "parameter_count", "-", "item", ".", "formal_first", "+", "1", ")", "then",
  "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "frame", ":=", "routine_frame", "(", "text", ",", "globals",
  ",", "info", ",", "index", ",", "header", ".", "position", ")", ";", "if", "frame", ".", "position", "=", "0",
  "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";"] := by
  simp only [prefixTokens, ApplicationPackageCompletion.Native.prefixCommands,
    ApplicationPackageCompletion.Native.fail, ApplicationPackageProcedure.Command.list, List.foldr,
    ApplicationPackageProcedure.Command.render, ApplicationPackageProcedure.Command.renderElse]
  decide +kernel

private theorem lex_0 : SourceBridge.expectedTokens "while Take_Token (Text, Frame.Position, Begin_Keyword) = 0 loop" =
    ["while", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")", "=", "0", "loop"] := by decide +kernel

private theorem lex_1 : SourceBridge.expectedTokens "pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0); pragma Loop_Variant (Increases => Frame.Position);" =
    ["pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "frame", ")", "and", "then", "frame", ".", "position", ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "frame", ".", "position", ")", ";"] := by decide +kernel

private theorem lex_2 : SourceBridge.expectedTokens "Before := Frame.Position; First := Skip_At (Text, Frame.Position); Last := Name_After (Text, First);" =
    ["before", ":=", "frame", ".", "position", ";", "first", ":=", "skip_at", "(", "text", ",", "frame", ".", "position", ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";"] := by decide +kernel

private theorem lex_3 : SourceBridge.expectedTokens "if Item.Count > 0 and then (for some I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 => Packages.Same_Name (Text, (First, Last), Info.Parameters (I).Body_Name)) then Globals := Invalid_State; return; end if;" =
    ["if", "item", ".", "count", ">", "0", "and", "then", "(", "for", "some", "i", "in", "item", ".", "formal_first", "..", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", "=>", "packages", ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "info", ".", "parameters", "(", "i", ")", ".", "body_name", ")", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_4 : SourceBridge.expectedTokens "Object := Package_Object_At (Text, Frame, Info, Local => True, Catalog => Catalog); if Object.Frame.Position <= Before then Globals := Invalid_State; return; end if;" =
    ["object", ":=", "package_object_at", "(", "text", ",", "frame", ",", "info", ",", "local", "=>", "true", ",", "catalog", "=>", "catalog", ")", ";", "if", "object", ".", "frame", ".", "position", "<=", "before", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_5 : SourceBridge.expectedTokens "Reads := Packages.Union (Reads, Object.Reads); Frame := Object.Frame; end loop;" =
    ["reads", ":=", "packages", ".", "union", "(", "reads", ",", "object", ".", "reads", ")", ";", "frame", ":=", "object", ".", "frame", ";", "end", "loop", ";"] := by decide +kernel

private theorem lex_6 : SourceBridge.expectedTokens "Frame.Position := Take_Token (Text, Frame.Position, Begin_Keyword);" =
    ["frame", ".", "position", ":=", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")", ";"] := by decide +kernel

private theorem lex_7 : SourceBridge.expectedTokens "if Item.Count > 0 then for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop" =
    ["if", "item", ".", "count", ">", "0", "then", "for", "i", "in", "item", ".", "formal_first", "..", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", "loop"] := by decide +kernel

private theorem lex_8 : SourceBridge.expectedTokens "pragma Loop_Invariant (Valid_State (Text, Frame) and then Frame.Position > 0); Formal := Info.Parameters (I); if Formal.Mode = Procedures.Output then" =
    ["pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "frame", ")", "and", "then", "frame", ".", "position", ">", "0", ")", ";", "formal", ":=", "info", ".", "parameters", "(", "i", ")", ";", "if", "formal", ".", "mode", "=", "procedures", ".", "output", "then"] := by decide +kernel

private theorem lex_9 : SourceBridge.expectedTokens "if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if; First := Skip_At (Text, Frame.Position); Last := Name_After (Text, First);" =
    ["if", "not", "packages", ".", "valid_name", "(", "text", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "first", ":=", "skip_at", "(", "text", ",", "frame", ".", "position", ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";"] := by decide +kernel

private theorem lex_10 : SourceBridge.expectedTokens "if not Packages.Same_Name (Text, (First, Last), Formal.Body_Name) then Globals := Invalid_State; return; end if; Value_First := Take_Token (Text, Last, Assignment);" =
    ["if", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "value_first", ":=", "take_token", "(", "text", ",", "last", ",", "assignment", ")", ";"] := by decide +kernel

private theorem lex_11 : SourceBridge.expectedTokens "declare Context : constant Body_Context := (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0); begin" =
    ["declare", "context", ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "false", ",", "false", ")", ")", "with", "delta", "declaration_count", "=>", "0", ")", ";", "begin"] := by decide +kernel

private theorem lex_12 : SourceBridge.expectedTokens "declare Value : constant Input_Result := Read_Function_Input (Text, Context, Value_First, Initial_Flow (Context), Catalog, (Formal.Body_Name.First, Formal.Body_Name.After, Formal.Kind, Formal.Bounds, 0)," =
    ["declare", "value", ":", "constant", "input_result", ":=", "read_function_input", "(", "text", ",", "context", ",", "value_first", ",", "initial_flow", "(", "context", ")", ",", "catalog", ",", "(", "formal", ".", "body_name", ".", "first", ",", "formal", ".", "body_name", ".", "after", ",", "formal", ".", "kind", ",", "formal", ".", "bounds", ",", "0", ")", ","] := by decide +kernel

private theorem lex_13 : SourceBridge.expectedTokens "Ordinary_Input, Array_Bindings.Empty_Values); begin Value_After := Value.After; Reads := Packages.Union (Reads, Value.Reads.State_Reads); end;" =
    ["ordinary_input", ",", "array_bindings", ".", "empty_values", ")", ";", "begin", "value_after", ":=", "value", ".", "after", ";", "reads", ":=", "packages", ".", "union", "(", "reads", ",", "value", ".", "reads", ".", "state_reads", ")", ";", "end", ";"] := by decide +kernel

private theorem lex_14 : SourceBridge.expectedTokens "end; Following := Take_Token (Text, Value_After, Semicolon); if Following <= Frame.Position then Globals := Invalid_State; return; end if; Frame.Position := Following;" =
    ["end", ";", "following", ":=", "take_token", "(", "text", ",", "value_after", ",", "semicolon", ")", ";", "if", "following", "<=", "frame", ".", "position", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "frame", ".", "position", ":=", "following", ";"] := by decide +kernel

private theorem lex_15 : SourceBridge.expectedTokens "Initialized := True; end if; end loop;" =
    ["initialized", ":=", "true", ";", "end", "if", ";", "end", "loop", ";"] := by decide +kernel

private theorem lex_16 : SourceBridge.expectedTokens "for I in Item.Formal_First .. Item.Formal_First + Item.Count - 1 loop" =
    ["for", "i", "in", "item", ".", "formal_first", "..", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", "loop"] := by decide +kernel

private theorem lex_17 : SourceBridge.expectedTokens "Formal := Info.Parameters (I); if Formal.Mode = Procedures.Output then if not Packages.Valid_Name (Text, Formal.Body_Name) then Globals := Invalid_State; return; end if;" =
    ["formal", ":=", "info", ".", "parameters", "(", "i", ")", ";", "if", "formal", ".", "mode", "=", "procedures", ".", "output", "then", "if", "not", "packages", ".", "valid_name", "(", "text", ",", "formal", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_18 : SourceBridge.expectedTokens "Mark := (Formal.Body_Type_Name, Formal.Body_Type_Name.After, Formal.Kind, Formal.Bounds, Formal.Type_Identity);" =
    ["mark", ":=", "(", "formal", ".", "body_type_name", ",", "formal", ".", "body_type_name", ".", "after", ",", "formal", ".", "kind", ",", "formal", ".", "bounds", ",", "formal", ".", "type_identity", ")", ";"] := by decide +kernel

private theorem lex_19 : SourceBridge.expectedTokens "Append_Package_Formal (Frame, Formal.Body_Name, Mark, Formal.Mode); if Frame.Position = 0 then Globals := Invalid_State; return; end if; end if; end loop; end if;" =
    ["append_package_formal", "(", "frame", ",", "formal", ".", "body_name", ",", "mark", ",", "formal", ".", "mode", ")", ";", "if", "frame", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "if", ";", "end", "loop", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_20 : SourceBridge.expectedTokens "if not Valid_State (Text, Frame) then Globals := Invalid_State; return; end if;" =
    ["if", "not", "valid_state", "(", "text", ",", "frame", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_21 : SourceBridge.expectedTokens "declare Context : constant Body_Context := (Context_Of ((Frame, Initialized, False), Procedure_Effects => Item.Kind = Packages.Procedure_Routine) with delta Declaration_Count => 0);" =
    ["declare", "context", ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "initialized", ",", "false", ")", ",", "procedure_effects", "=>", "item", ".", "kind", "=", "packages", ".", "procedure_routine", ")", "with", "delta", "declaration_count", "=>", "0", ")", ";"] := by decide +kernel

private theorem lex_22 : SourceBridge.expectedTokens "Input : Application_Scan := Application_Of (Body_Of ((Frame, Initialized, False), Procedure_Effects => Item.Kind = Packages.Procedure_Routine)); Input_Count : constant Scalar_Expressions.Binding_Count := Input.Count; Result : Application_Scan (Input_Count);" =
    ["input", ":", "application_scan", ":=", "application_of", "(", "body_of", "(", "(", "frame", ",", "initialized", ",", "false", ")", ",", "procedure_effects", "=>", "item", ".", "kind", "=", "packages", ".", "procedure_routine", ")", ")", ";", "input_count", ":", "constant", "scalar_expressions", ".", "binding_count", ":=", "input", ".", "count", ";", "result", ":", "application_scan", "(", "input_count", ")", ";"] := by decide +kernel

private theorem lex_23 : SourceBridge.expectedTokens "begin Input.Allow_Procedure_Calls := Item.Kind = Packages.Procedure_Routine; Input.Scan.Reads.State_Reads := Reads;" =
    ["begin", "input", ".", "allow_procedure_calls", ":=", "item", ".", "kind", "=", "packages", ".", "procedure_routine", ";", "input", ".", "scan", ".", "reads", ".", "state_reads", ":=", "reads", ";"] := by decide +kernel

private theorem lex_24 : SourceBridge.expectedTokens "Result := Application_Tail (Text, Context, Input, (if Item.Kind = Packages.Function_Routine then Return_Only else End_Only), Item.Kind = Packages.Procedure_Routine and then not Initialized, Catalog, Procedures.Empty_Metadata);" =
    ["result", ":=", "application_tail", "(", "text", ",", "context", ",", "input", ",", "(", "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "then", "return_only", "else", "end_only", ")", ",", "item", ".", "kind", "=", "packages", ".", "procedure_routine", "and", "then", "not", "initialized", ",", "catalog", ",", "procedures", ".", "empty_metadata", ")", ";"] := by decide +kernel

private theorem lex_25 : SourceBridge.expectedTokens "if Result.Scan.Position = 0 then Globals := Invalid_State; return; end if; if Item.Kind = Packages.Function_Routine then" =
    ["if", "result", ".", "scan", ".", "position", "=", "0", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "if", "item", ".", "kind", "=", "packages", ".", "function_routine", "then"] := by decide +kernel

private theorem lex_26 : SourceBridge.expectedTokens "declare Value : constant Input_Result := Function_Return (Text, Context, Result.Scan, (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog); begin" =
    ["declare", "value", ":", "constant", "input_result", ":=", "function_return", "(", "text", ",", "context", ",", "result", ".", "scan", ",", "(", "0", ",", "item", ".", "result_kind", ",", "item", ".", "result_bounds", ",", "0", ")", ",", "catalog", ")", ";", "begin"] := by decide +kernel

private theorem lex_27 : SourceBridge.expectedTokens "Value_After := Value.After; Result.Scan.Reads := Scalar_Expressions.Union_Reads (Result.Scan.Reads, Value.Reads); end;" =
    ["value_after", ":=", "value", ".", "after", ";", "result", ".", "scan", ".", "reads", ":=", "scalar_expressions", ".", "union_reads", "(", "result", ".", "scan", ".", "reads", ",", "value", ".", "reads", ")", ";", "end", ";"] := by decide +kernel

private theorem lex_28 : SourceBridge.expectedTokens "Result.Scan.Position := Take_Token (Text, Value_After, Semicolon); if Result.Scan.Position = 0 or else Result.Scan.Writes /= Packages.Empty_State_Set then Globals := Invalid_State; return; end if; end if;" =
    ["result", ".", "scan", ".", "position", ":=", "take_token", "(", "text", ",", "value_after", ",", "semicolon", ")", ";", "if", "result", ".", "scan", ".", "position", "=", "0", "or", "else", "result", ".", "scan", ".", "writes", "/=", "packages", ".", "empty_state_set", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_29 : SourceBridge.expectedTokens "First := Skip_At (Text, Take_Token (Text, Result.Scan.Position, End_Keyword)); Last := Name_After (Text, First); Following := Take_Token (Text, Last, Semicolon);" =
    ["first", ":=", "skip_at", "(", "text", ",", "take_token", "(", "text", ",", "result", ".", "scan", ".", "position", ",", "end_keyword", ")", ")", ";", "last", ":=", "name_after", "(", "text", ",", "first", ")", ";", "following", ":=", "take_token", "(", "text", ",", "last", ",", "semicolon", ")", ";"] := by decide +kernel

private theorem lex_30 : SourceBridge.expectedTokens "if Following <= Original or else not Packages.Same_Name (Text, (First, Last), Item.Body_Name) then Globals := Invalid_State; return; end if;" =
    ["if", "following", "<=", "original", "or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",", "item", ".", "body_name", ")", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_31 : SourceBridge.expectedTokens "if Item.Kind = Packages.Procedure_Routine then Item.Effects := Completed_Effects (Result.Scan); Info.Direct_Uses := Names.Union (Info.Direct_Uses, Item.Effects.Direct_Uses); end if;" =
    ["if", "item", ".", "kind", "=", "packages", ".", "procedure_routine", "then", "item", ".", "effects", ":=", "completed_effects", "(", "result", ".", "scan", ")", ";", "info", ".", "direct_uses", ":=", "names", ".", "union", "(", "info", ".", "direct_uses", ",", "item", ".", "effects", ".", "direct_uses", ")", ";", "end", "if", ";"] := by decide +kernel

private theorem lex_32 : SourceBridge.expectedTokens "Item.May_Read := Result.Scan.Reads.State_Reads; Item.May_Write := Result.Scan.Writes; Item.Assigned := Result.Scan.Assigned; end;" =
    ["item", ".", "may_read", ":=", "result", ".", "scan", ".", "reads", ".", "state_reads", ";", "item", ".", "may_write", ":=", "result", ".", "scan", ".", "writes", ";", "item", ".", "assigned", ":=", "result", ".", "scan", ".", "assigned", ";", "end", ";"] := by decide +kernel

private theorem lex_33 : SourceBridge.expectedTokens "declare Context : constant Body_Context := (Context_Of ((Frame, False, False)) with delta Declaration_Count => 0);" =
    ["declare", "context", ":", "constant", "body_context", ":=", "(", "context_of", "(", "(", "frame", ",", "false", ",", "false", ")", ")", "with", "delta", "declaration_count", "=>", "0", ")", ";"] := by decide +kernel

private theorem lex_34 : SourceBridge.expectedTokens "Value : constant Input_Result := Expression_Body (Text, Context, Frame.Position, (0, Item.Result_Kind, Item.Result_Bounds, 0), Catalog); begin" =
    ["value", ":", "constant", "input_result", ":=", "expression_body", "(", "text", ",", "context", ",", "frame", ".", "position", ",", "(", "0", ",", "item", ".", "result_kind", ",", "item", ".", "result_bounds", ",", "0", ")", ",", "catalog", ")", ";", "begin"] := by decide +kernel

private theorem lex_35 : SourceBridge.expectedTokens "if Value.After <= Original then Globals := Invalid_State; return; end if; Following := Value.After;" =
    ["if", "value", ".", "after", "<=", "original", "then", "globals", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "following", ":=", "value", ".", "after", ";"] := by decide +kernel

private theorem lex_36 : SourceBridge.expectedTokens "Item.May_Read := Value.Reads.State_Reads; Item.May_Write := Packages.Empty_State_Set; Item.Assigned := False; end;" =
    ["item", ".", "may_read", ":=", "value", ".", "reads", ".", "state_reads", ";", "item", ".", "may_write", ":=", "packages", ".", "empty_state_set", ";", "item", ".", "assigned", ":=", "false", ";", "end", ";"] := by decide +kernel

private theorem lex_37 : SourceBridge.expectedTokens "if Item.Kind = Packages.Function_Routine and then Take_Token (Text, Frame.Position, Left_Parenthesis) /= 0 then" =
    ["if", "item", ".", "kind", "=", "packages", ".", "function_routine", "and", "then", "take_token", "(", "text", ",", "frame", ".", "position", ",", "left_parenthesis", ")", "/=", "0", "then"] := by decide +kernel

private theorem lex_38 : SourceBridge.expectedTokens "end if;" =
    ["end", "if", ";"] := by decide +kernel

private theorem lex_39 : SourceBridge.expectedTokens "declare Catalog : constant Function_Catalog := Package_Catalog (Frame, Info, Item); begin" =
    ["declare", "catalog", ":", "constant", "function_catalog", ":=", "package_catalog", "(", "frame", ",", "info", ",", "item", ")", ";", "begin"] := by decide +kernel

private theorem lex_40 : SourceBridge.expectedTokens "Item.Body_After := Following; Info.Routines (Index) := Item; Info.Completed := Index;" =
    ["item", ".", "body_after", ":=", "following", ";", "info", ".", "routines", "(", "index", ")", ":=", "item", ";", "info", ".", "completed", ":=", "index", ";"] := by decide +kernel

private theorem lex_41 : SourceBridge.expectedTokens "Info.Assigned := Info.Assigned or Item.Assigned; Globals.Position := Following; end;" =
    ["info", ".", "assigned", ":=", "info", ".", "assigned", "or", "item", ".", "assigned", ";", "globals", ".", "position", ":=", "following", ";", "end", ";"] := by decide +kernel

private theorem lex_42 : SourceBridge.expectedTokens "end Package_Completion_At;" =
    ["end", "package_completion_at", ";"] := by decide +kernel

private theorem headerTokens : ApplicationPackageBodies.SourceChecks.completionHeader =
    ["(", "text", ":", "string", ";", "globals", ":", "in", "out", "parser_state", ";", "info", ":", "in", "out", "packages", ".", "metadata", ")", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "globals", ")", ",", "post", "=>", "valid_state", "(", "text", ",", "globals", ")", "and", "then", "(", "globals", ".", "position", "=", "0", "or", "else", "(", "globals", ".", "position", ">", "globals", ".", "position", "'", "old", "and", "then", "info", ".", "completed", ">", "info", ".", "completed", "'", "old", ")", ")"] := by decide +kernel

theorem checked : Checked tokens where
  header := by rw [headerTokens]; decide +kernel
  body := by
    simp only [bodyTokens, initTokens, implementation, Choice.render, Arm.render, ordinaryTree, OrdinaryTree.render,
      lex_0, lex_1, lex_2, lex_3, lex_4, lex_5, lex_6, lex_7,
      lex_8, lex_9, lex_10, lex_11, lex_12, lex_13, lex_14, lex_15,
      lex_16, lex_17, lex_18, lex_19, lex_20, lex_21, lex_22, lex_23,
      lex_24, lex_25, lex_26, lex_27, lex_28, lex_29, lex_30, lex_31,
      lex_32, lex_33, lex_34, lex_35, lex_36, lex_37, lex_38, lex_39,
      lex_40, lex_41, lex_42]
    decide +kernel

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative.Candidate
