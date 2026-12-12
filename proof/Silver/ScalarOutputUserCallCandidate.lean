module

public import Silver.ScalarOutputUserCall
import all Init.Data.Repr

@[expose] public section
namespace Silver.ScalarFunctions.Occurrence.Mixed.UserCall
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Original implementation of Read_User_Call. The complete-file source check compares the uniquely selected header and body with this candidate. -/
def fragment : List String := [
  "function", "read_user_call", "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
  "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog", ";", "expected_kind", ":", "functions",
  ".", "scalar_kind", ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array", ";", "protected_getter", ":", "boolean", ":=", "false", ")",
  "return", "scalar_expressions", ".", "expression_result", "is", "head", ":", "constant", "function_head", ":=", "call_function_head", "(", "text",
  ",", "context", ",", "catalog", ",", "position", ",", "policy", ".", "mask", ",", "protected_getter", ")", ";", "begin",
  "if", "head", ".", "origin", "=", "no_function", "then", "return", "scalar_expressions", ".", "invalid", ";", "end",
  "if", ";", "declare", "item", ":", "constant", "functions", ".", "signature", ":=", "function_signature", "(", "catalog",
  ",", "head", ")", ";", "limit", ":", "constant", "functions", ".", "formal_count", ":=", "input_limit", "(",
  "catalog", ",", "head", ")", ";", "start", ":", "constant", "literal_position", ":=", "take_token", "(", "text",
  ",", "head", ".", "after", ",", "left_parenthesis", ")", ";", "last", ":", "functions", ".", "formal_index",
  ";", "begin", "if", "item", ".", "result_kind", "/=", "expected_kind", "or", "else", "scalars", ".", "is_empty",
  "(", "item", ".", "result_bounds", ")", "then", "return", "scalar_expressions", ".", "invalid", ";", "elsif", "head",
  ".", "origin", "=", "library_function", "and", "then", "(", "catalog", ".", "library_info", ".", "routines", "(",
  "head", ".", "library_id", ")", ".", "may_write", "/=", "packages", ".", "empty_state_set", "or", "else", "not",
  "packages", ".", "within", "(", "catalog", ".", "library_info", ".", "routines", "(", "head", ".", "library_id",
  ")", ".", "may_read", ",", "catalog", ".", "library_info", ".", "state_count", ")", ")", "then", "return",
  "scalar_expressions", ".", "invalid", ";", "elsif", "item", ".", "count", "=", "0", "then", "return", "(",
  "if", "start", "/=", "0", "then", "scalar_expressions", ".", "invalid", "else", "call_value", "(", "catalog", ",",
  "head", ",", "policy", ".", "watch", ",", "(", "head", ".", "after", ",", "scalar_expressions", ".",
  "no_reads", ")", ")", ")", ";", "elsif", "start", "<=", "position", "or", "else", "item", ".",
  "formal_first", "=", "0", "or", "else", "item", ".", "formal_first", ">", "limit", "or", "else", "item",
  ".", "count", ">", "limit", "-", "item", ".", "formal_first", "+", "1", "or", "else", "not",
  "group_contains", "(", "text", ",", "start", ",", "matching_close", ")", "then", "return", "scalar_expressions", ".", "invalid",
  ";", "end", "if", ";", "last", ":=", "item", ".", "formal_first", "+", "item", ".", "count",
  "-", "1", ";", "if", "head", ".", "origin", "=", "library_function", "and", "then", "not", "library_inputs_valid",
  "(", "catalog", ",", "item", ".", "formal_first", ",", "last", ")", "then", "return", "scalar_expressions", ".",
  "invalid", ";", "end", "if", ";", "if", "item", ".", "count", "=", "1", "then", "declare",
  "step", ":", "constant", "input_step", ":=", "read_input_step", "(", "text", ",", "context", ",", "start", ",",
  "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "last", ",", "last",
  ",", "last", ",", "false", ",", "no_function_inputs", ")", ";", "begin", "return", "call_value", "(", "catalog",
  ",", "head", ",", "policy", ".", "watch", ",", "(", "step", ".", "after", ",", "step",
  ".", "reads", ")", ")", ";", "end", ";", "end", "if", ";", "return", "call_value", "(",
  "catalog", ",", "head", ",", "policy", ".", "watch", ",", "read_many_inputs", "(", "text", ",", "context",
  ",", "start", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",",
  "item", ".", "formal_first", ",", "last", ")", ")", ";", "end", ";", "end", "read_user_call", ";"]

private theorem lexCallPiece0 : SourceBridge.expectedTokens "Item.Result_Kind /= Expected_Kind or else Scalars.Is_Empty (Item.Result_Bounds)" =
    ["item", ".", "result_kind", "/=", "expected_kind", "or", "else", "scalars", ".", "is_empty", "(", "item", ".", "result_bounds", ")"] := by decide +kernel

private theorem lexCallPiece1 : SourceBridge.expectedTokens "Head.Origin = Library_Function and then (Catalog.Library_Info.Routines (Head.Library_Id).May_Write /= Packages.Empty_State_Set or else not" =
    ["head", ".", "origin", "=", "library_function", "and", "then", "(", "catalog", ".", "library_info", ".", "routines", "(", "head", ".", "library_id", ")", ".", "may_write", "/=", "packages", ".", "empty_state_set", "or", "else", "not"] := by decide +kernel

private theorem lexCallPiece2 : SourceBridge.expectedTokens "Packages.Within (Catalog.Library_Info.Routines (Head.Library_Id).May_Read, Catalog.Library_Info.State_Count))" =
    ["packages", ".", "within", "(", "catalog", ".", "library_info", ".", "routines", "(", "head", ".", "library_id", ")", ".", "may_read", ",", "catalog", ".", "library_info", ".", "state_count", ")", ")"] := by decide +kernel

private theorem lexCallPiece3 : SourceBridge.expectedTokens "Start <= Position or else Item.Formal_First = 0 or else Item.Formal_First > Limit or else Item.Count > Limit - Item.Formal_First + 1 or else" =
    ["start", "<=", "position", "or", "else", "item", ".", "formal_first", "=", "0", "or", "else", "item", ".", "formal_first", ">", "limit", "or", "else", "item", ".", "count", ">", "limit", "-", "item", ".", "formal_first", "+", "1", "or", "else"] := by decide +kernel

private theorem lexCallPiece4 : SourceBridge.expectedTokens "not Group_Contains (Text, Start, Matching_Close)" =
    ["not", "group_contains", "(", "text", ",", "start", ",", "matching_close", ")"] := by decide +kernel

private theorem lexCallPiece5 : SourceBridge.expectedTokens "Head.Origin = Library_Function and then not Library_Inputs_Valid (Catalog, Item.Formal_First, Last)" =
    ["head", ".", "origin", "=", "library_function", "and", "then", "not", "library_inputs_valid", "(", "catalog", ",", "item", ".", "formal_first", ",", "last", ")"] := by decide +kernel

private theorem lexCallPiece6 : SourceBridge.expectedTokens "Head : constant Function_Head := Call_Function_Head (Text, Context, Catalog, Position, Policy.Mask, Protected_Getter); begin if Head.Origin = No_Function then" =
    ["head", ":", "constant", "function_head", ":=", "call_function_head", "(", "text", ",", "context", ",", "catalog", ",", "position", ",", "policy", ".", "mask", ",", "protected_getter", ")", ";", "begin", "if", "head", ".", "origin", "=", "no_function", "then"] := by decide +kernel

private theorem lexCallPiece7 : SourceBridge.expectedTokens "return Scalar_Expressions.Invalid; end if; declare Item : constant Functions.Signature := Function_Signature (Catalog, Head); Limit :" =
    ["return", "scalar_expressions", ".", "invalid", ";", "end", "if", ";", "declare", "item", ":", "constant", "functions", ".", "signature", ":=", "function_signature", "(", "catalog", ",", "head", ")", ";", "limit", ":"] := by decide +kernel

private theorem lexCallPiece8 : SourceBridge.expectedTokens "constant Functions.Formal_Count := Input_Limit (Catalog, Head); Start : constant Literal_Position := Take_Token (Text, Head.After," =
    ["constant", "functions", ".", "formal_count", ":=", "input_limit", "(", "catalog", ",", "head", ")", ";", "start", ":", "constant", "literal_position", ":=", "take_token", "(", "text", ",", "head", ".", "after", ","] := by decide +kernel

private theorem lexCallPiece9 : SourceBridge.expectedTokens "Left_Parenthesis); Last : Functions.Formal_Index; begin if" =
    ["left_parenthesis", ")", ";", "last", ":", "functions", ".", "formal_index", ";", "begin", "if"] := by decide +kernel

private theorem lexCallPiece10 : SourceBridge.expectedTokens "then return Scalar_Expressions.Invalid; elsif" =
    ["then", "return", "scalar_expressions", ".", "invalid", ";", "elsif"] := by decide +kernel

private theorem lexCallPiece11 : SourceBridge.expectedTokens "then return Scalar_Expressions.Invalid; elsif Item.Count = 0 then return (if Start /= 0 then Scalar_Expressions.Invalid else Call_Value" =
    ["then", "return", "scalar_expressions", ".", "invalid", ";", "elsif", "item", ".", "count", "=", "0", "then", "return", "(", "if", "start", "/=", "0", "then", "scalar_expressions", ".", "invalid", "else", "call_value"] := by decide +kernel

private theorem lexCallPiece12 : SourceBridge.expectedTokens "(Catalog, Head, Policy.Watch, (Head.After, Scalar_Expressions.No_Reads))); elsif" =
    ["(", "catalog", ",", "head", ",", "policy", ".", "watch", ",", "(", "head", ".", "after", ",", "scalar_expressions", ".", "no_reads", ")", ")", ")", ";", "elsif"] := by decide +kernel

private theorem lexCallPiece13 : SourceBridge.expectedTokens "then return Scalar_Expressions.Invalid; end if; Last := Item.Formal_First + Item.Count - 1; if" =
    ["then", "return", "scalar_expressions", ".", "invalid", ";", "end", "if", ";", "last", ":=", "item", ".", "formal_first", "+", "item", ".", "count", "-", "1", ";", "if"] := by decide +kernel

private theorem lexCallPiece14 : SourceBridge.expectedTokens "then return Scalar_Expressions.Invalid; end if; if Item.Count = 1 then declare Step : constant Input_Step := Read_Input_Step (Text, Context," =
    ["then", "return", "scalar_expressions", ".", "invalid", ";", "end", "if", ";", "if", "item", ".", "count", "=", "1", "then", "declare", "step", ":", "constant", "input_step", ":=", "read_input_step", "(", "text", ",", "context", ","] := by decide +kernel

private theorem lexCallPiece15 : SourceBridge.expectedTokens "Start, Facts, Catalog, Head, Policy, Initials, Last, Last, Last, False, No_Function_Inputs); begin return Call_Value (Catalog, Head," =
    ["start", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "last", ",", "last", ",", "last", ",", "false", ",", "no_function_inputs", ")", ";", "begin", "return", "call_value", "(", "catalog", ",", "head", ","] := by decide +kernel

private theorem lexCallPiece16 : SourceBridge.expectedTokens "Policy.Watch, (Step.After, Step.Reads)); end; end if; return Call_Value (Catalog, Head, Policy.Watch, Read_Many_Inputs (Text, Context, Start," =
    ["policy", ".", "watch", ",", "(", "step", ".", "after", ",", "step", ".", "reads", ")", ")", ";", "end", ";", "end", "if", ";", "return", "call_value", "(", "catalog", ",", "head", ",", "policy", ".", "watch", ",", "read_many_inputs", "(", "text", ",", "context", ",", "start", ","] := by decide +kernel

private theorem lexCallPiece17 : SourceBridge.expectedTokens "Facts, Catalog, Head, Policy, Initials, Item.Formal_First, Last)); end; end Read_User_Call;" =
    ["facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "item", ".", "formal_first", ",", "last", ")", ")", ";", "end", ";", "end", "read_user_call", ";"] := by decide +kernel

private theorem lexCallPiece18 : SourceBridge.expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Expected_Kind :" =
    ["(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":", "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog", ";", "expected_kind", ":"] := by decide +kernel

private theorem lexCallPiece19 : SourceBridge.expectedTokens "Functions.Scalar_Kind; Policy : Input_Policy; Initials : Array_Bindings.Element_Array; Protected_Getter : Boolean := False) return Scalar_Expressions.Expression_Result" =
    ["functions", ".", "scalar_kind", ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array", ";", "protected_getter", ":", "boolean", ":=", "false", ")", "return", "scalar_expressions", ".", "expression_result"] := by decide +kernel

theorem checkFragment : Checked fragment where
  signature := by
    simp only [header, lexCallPiece18, lexCallPiece19]
    decide +kernel
  body := by
    simp only [Body.render, implementation, Guard.render, lexCallPiece0, lexCallPiece1, lexCallPiece2, lexCallPiece3, lexCallPiece4, lexCallPiece5,
      lexCallPiece6, lexCallPiece7, lexCallPiece8, lexCallPiece9, lexCallPiece10, lexCallPiece11,
      lexCallPiece12, lexCallPiece13, lexCallPiece14, lexCallPiece15, lexCallPiece16, lexCallPiece17]
    decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.UserCall
