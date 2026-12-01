module

public import Silver.ScalarOutputManyInputs
import all Init.Data.Repr

@[expose] public section
namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The original declarations from Mark_Input through Read_Many_Inputs. The
complete-file proof compares each unique extraction with this candidate. -/
def loopFragment : List String := [
  "function", "mark_input", "(", "seen", ":", "function_input_set", ";", "slot", ":", "functions", ".", "formal_index", ")",
  "return", "function_input_set", "with", "global", "=>", "null", ",", "post", "=>", "(", "for", "all", "i",
  "in", "functions", ".", "formal_index", "=>", "mark_input", "'", "result", "(", "i", ")", "=", "(",
  "if", "i", "=", "slot", "then", "true", "else", "seen", "(", "i", ")", ")", ")",
  ";", "function", "mark_input", "(", "seen", ":", "function_input_set", ";", "slot", ":", "functions", ".", "formal_index",
  ")", "return", "function_input_set", "is", "(", "seen", "with", "delta", "slot", "=>", "true", ")", ";",
  "function", "input_tail_model", "(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":",
  "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog", ";", "head", ":", "function_head",
  ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array", ";", "first", ",",
  "last", ",", "ordinal", ":", "functions", ".", "formal_index", ";", "named", ":", "boolean", ";", "seen",
  ":", "function_input_set", ";", "reads", ":", "scalar_expressions", ".", "read_effect", ")", "return", "input_result", "with", "ghost",
  "=>", "static", ",", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=",
  "1", "and", "then", "text", "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position",
  "<=", "text", "'", "last", "+", "1", "and", "then", "valid_context", "(", "text", ",", "context",
  ")", "and", "then", "valid_flow", "(", "context", ",", "facts", ")", "and", "then", "valid_function_catalog", "(",
  "text", ",", "catalog", ")", "and", "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask",
  ".", "first", ",", "policy", ".", "mask", ".", "after", ")", "and", "then", "valid_function_head", "(",
  "catalog", ",", "head", ")", "and", "then", "first", "<=", "ordinal", "and", "then", "ordinal", "<=",
  "last", "and", "then", "last", "<=", "input_limit", "(", "catalog", ",", "head", ")", ",", "post",
  "=>", "(", "runtime", "=>", "(", "if", "input_tail_model", "'", "result", ".", "after", "=", "0",
  "then", "input_tail_model", "'", "result", "=", "invalid_input", "else", "input_tail_model", "'", "result", ".", "after", "in",
  "position", "+", "1", "..", "text", "'", "last", "+", "1", ")", ",", "static", "=>",
  "(", "if", "valid_read_effect", "(", "catalog", ",", "policy", ".", "watch", ",", "reads", ")", "then",
  "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",", "input_tail_model", "'", "result", ".", "after",
  ",", "input_tail_model", "'", "result", ".", "reads", ")", ")", ")", ",", "subprogram_variant", "=>", "(",
  "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-", "position", ",", "decreases",
  "=>", "76", ")", ";", "function", "input_tail_model", "(", "text", ":", "string", ";", "context", ":",
  "body_context", ";", "position", ":", "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog",
  ";", "head", ":", "function_head", ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".",
  "element_array", ";", "first", ",", "last", ",", "ordinal", ":", "functions", ".", "formal_index", ";", "named",
  ":", "boolean", ";", "seen", ":", "function_input_set", ";", "reads", ":", "scalar_expressions", ".", "read_effect", ")",
  "return", "input_result", "is", "(", "declare", "step", ":", "constant", "input_step", ":=", "read_input_step", "(", "text",
  ",", "context", ",", "position", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",",
  "initials", ",", "first", ",", "last", ",", "ordinal", ",", "named", ",", "seen", ")", ";",
  "begin", "(", "if", "step", ".", "after", "=", "0", "then", "invalid_input", "else", "(", "declare",
  "combined", ":", "constant", "scalar_expressions", ".", "read_effect", ":=", "scalar_expressions", ".", "union_reads", "(", "reads", ",",
  "step", ".", "reads", ")", ";", "begin", "(", "if", "ordinal", "=", "last", "then", "(",
  "step", ".", "after", ",", "combined", ")", "else", "input_tail_model", "(", "text", ",", "context", ",",
  "step", ".", "after", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials",
  ",", "first", ",", "last", ",", "ordinal", "+", "1", ",", "step", ".", "named", ",",
  "mark_input", "(", "seen", ",", "step", ".", "selected", ")", ",", "combined", ")", ")", ")",
  ")", ")", ";", "function", "read_many_inputs", "(", "text", ":", "string", ";", "context", ":", "body_context",
  ";", "position", ":", "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog", ";",
  "head", ":", "function_head", ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array",
  ";", "first", ",", "last", ":", "functions", ".", "formal_index", ")", "return", "input_result", "with", "global",
  "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text",
  "'", "length", "in", "1", "..", "max_source_length", "and", "then", "position", "<=", "text", "'", "last",
  "+", "1", "and", "then", "valid_context", "(", "text", ",", "context", ")", "and", "then", "valid_flow",
  "(", "context", ",", "facts", ")", "and", "then", "valid_function_catalog", "(", "text", ",", "catalog", ")",
  "and", "then", "valid_name_state", "(", "text", ",", "policy", ".", "mask", ".", "first", ",", "policy",
  ".", "mask", ".", "after", ")", "and", "then", "valid_function_head", "(", "catalog", ",", "head", ")",
  "and", "then", "first", "<", "last", "and", "then", "last", "<=", "input_limit", "(", "catalog", ",",
  "head", ")", ",", "post", "=>", "(", "runtime", "=>", "(", "if", "read_many_inputs", "'", "result",
  ".", "after", "=", "0", "then", "read_many_inputs", "'", "result", "=", "invalid_input", "else", "read_many_inputs", "'",
  "result", ".", "after", "in", "position", "+", "1", "..", "text", "'", "last", "+", "1",
  ")", ",", "static", "=>", "read_many_inputs", "'", "result", "=", "input_tail_model", "(", "text", ",", "context",
  ",", "position", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",",
  "first", ",", "last", ",", "first", ",", "false", ",", "no_function_inputs", ",", "scalar_expressions", ".", "no_reads",
  ")", "and", "then", "valid_result_reads", "(", "catalog", ",", "policy", ".", "watch", ",", "read_many_inputs", "'",
  "result", ".", "after", ",", "read_many_inputs", "'", "result", ".", "reads", ")", ")", ",", "subprogram_variant",
  "=>", "(", "decreases", "=>", "(", "text", "'", "last", "+", "1", ")", "-", "position",
  ",", "decreases", "=>", "77", ")", ";", "function", "read_many_inputs", "(", "text", ":", "string", ";",
  "context", ":", "body_context", ";", "position", ":", "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog",
  ":", "function_catalog", ";", "head", ":", "function_head", ";", "policy", ":", "input_policy", ";", "initials", ":",
  "array_bindings", ".", "element_array", ";", "first", ",", "last", ":", "functions", ".", "formal_index", ")", "return",
  "input_result", "is", "cursor", ":", "literal_position", ":=", "position", ";", "named", ":", "boolean", ":=", "false",
  ";", "seen", ":", "function_input_set", ":=", "no_function_inputs", ";", "reads", ":", "scalar_expressions", ".", "read_effect", ":=",
  "scalar_expressions", ".", "no_reads", ";", "expected", ":", "constant", "input_result", ":=", "input_tail_model", "(", "text", ",",
  "context", ",", "position", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials",
  ",", "first", ",", "last", ",", "first", ",", "named", ",", "seen", ",", "reads", ")",
  "with", "ghost", "=>", "static", ";", "begin", "for", "ordinal", "in", "first", "..", "last", "loop",
  "pragma", "loop_invariant", "(", "cursor", "in", "position", "..", "text", "'", "last", "+", "1", ")",
  ";", "pragma", "loop_invariant", "(", "static", "=>", "expected", "=", "input_tail_model", "(", "text", ",", "context",
  ",", "cursor", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",",
  "first", ",", "last", ",", "ordinal", ",", "named", ",", "seen", ",", "reads", ")", ")",
  ";", "declare", "step", ":", "constant", "input_step", ":=", "read_input_step", "(", "text", ",", "context", ",",
  "cursor", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "first",
  ",", "last", ",", "ordinal", ",", "named", ",", "seen", ")", ";", "tail", ":", "constant",
  "input_result", ":=", "input_tail_model", "(", "text", ",", "context", ",", "cursor", ",", "facts", ",", "catalog",
  ",", "head", ",", "policy", ",", "initials", ",", "first", ",", "last", ",", "ordinal", ",",
  "named", ",", "seen", ",", "reads", ")", "with", "ghost", "=>", "static", ";", "begin", "if",
  "step", ".", "after", "=", "0", "then", "pragma", "assert", "(", "static", "=>", "expected", "=",
  "tail", "and", "then", "tail", "=", "invalid_input", ")", ";", "return", "invalid_input", ";", "end", "if",
  ";", "declare", "combined", ":", "constant", "scalar_expressions", ".", "read_effect", ":=", "scalar_expressions", ".", "union_reads", "(",
  "reads", ",", "step", ".", "reads", ")", ";", "begin", "if", "ordinal", "=", "last", "then",
  "pragma", "assert", "(", "static", "=>", "tail", "=", "(", "step", ".", "after", ",", "combined",
  ")", ")", ";", "return", "(", "step", ".", "after", ",", "combined", ")", ";", "end",
  "if", ";", "declare", "updated", ":", "constant", "function_input_set", ":=", "mark_input", "(", "seen", ",", "step",
  ".", "selected", ")", ";", "next", ":", "constant", "input_result", ":=", "input_tail_model", "(", "text", ",",
  "context", ",", "step", ".", "after", ",", "facts", ",", "catalog", ",", "head", ",", "policy",
  ",", "initials", ",", "first", ",", "last", ",", "ordinal", "+", "1", ",", "step", ".",
  "named", ",", "updated", ",", "combined", ")", "with", "ghost", "=>", "static", ";", "begin", "pragma",
  "assert", "(", "static", "=>", "tail", "=", "next", ")", ";", "seen", ":=", "updated", ";",
  "reads", ":=", "combined", ";", "named", ":=", "step", ".", "named", ";", "cursor", ":=", "step",
  ".", "after", ";", "end", ";", "end", ";", "end", ";", "end", "loop", ";", "return",
  "invalid_input", ";", "end", "read_many_inputs", ";"]

/- Bound each lexical reduction to a single short token sequence. -/
private theorem lexPiece0 : SourceBridge.expectedTokens "Seen := Updated;" =
    ["seen", ":=", "updated", ";"] := by decide +kernel

private theorem lexPiece1 : SourceBridge.expectedTokens "Reads := Combined;" =
    ["reads", ":=", "combined", ";"] := by decide +kernel

private theorem lexPiece2 : SourceBridge.expectedTokens "Named := Step.Named;" =
    ["named", ":=", "step", ".", "named", ";"] := by decide +kernel

private theorem lexPiece3 : SourceBridge.expectedTokens "Cursor := Step.After;" =
    ["cursor", ":=", "step", ".", "after", ";"] := by decide +kernel

private theorem lexPiece4 : SourceBridge.expectedTokens "Cursor : Literal_Position := Position; Named : Boolean := False; Seen : Function_Input_Set := No_Function_Inputs;" =
    ["cursor", ":", "literal_position", ":=", "position", ";", "named", ":", "boolean", ":=", "false", ";", "seen", ":", "function_input_set", ":=", "no_function_inputs", ";"] := by decide +kernel

private theorem lexPiece5 : SourceBridge.expectedTokens "Reads : Scalar_Expressions.Read_Effect := Scalar_Expressions.No_Reads;" =
    ["reads", ":", "scalar_expressions", ".", "read_effect", ":=", "scalar_expressions", ".", "no_reads", ";"] := by decide +kernel

private theorem lexPiece6 : SourceBridge.expectedTokens "Expected : constant Input_Result := Input_Tail_Model (Text, Context, Position, Facts, Catalog, Head, Policy, Initials, First, Last," =
    ["expected", ":", "constant", "input_result", ":=", "input_tail_model", "(", "text", ",", "context", ",", "position", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "first", ",", "last", ","] := by decide +kernel

private theorem lexPiece7 : SourceBridge.expectedTokens "First, Named, Seen, Reads) with Ghost => Static;" =
    ["first", ",", "named", ",", "seen", ",", "reads", ")", "with", "ghost", "=>", "static", ";"] := by decide +kernel

private theorem lexPiece8 : SourceBridge.expectedTokens "begin for Ordinal in First .. Last loop pragma Loop_Invariant (Cursor in Position .. Text'Last + 1);" =
    ["begin", "for", "ordinal", "in", "first", "..", "last", "loop", "pragma", "loop_invariant", "(", "cursor", "in", "position", "..", "text", "'", "last", "+", "1", ")", ";"] := by decide +kernel

private theorem lexPiece9 : SourceBridge.expectedTokens "pragma Loop_Invariant (Static => Expected = Input_Tail_Model (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials, First," =
    ["pragma", "loop_invariant", "(", "static", "=>", "expected", "=", "input_tail_model", "(", "text", ",", "context", ",", "cursor", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "first", ","] := by decide +kernel

private theorem lexPiece10 : SourceBridge.expectedTokens "Last, Ordinal, Named, Seen, Reads));" =
    ["last", ",", "ordinal", ",", "named", ",", "seen", ",", "reads", ")", ")", ";"] := by decide +kernel

private theorem lexPiece11 : SourceBridge.expectedTokens "declare Step : constant Input_Step := Read_Input_Step (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials, First, Last," =
    ["declare", "step", ":", "constant", "input_step", ":=", "read_input_step", "(", "text", ",", "context", ",", "cursor", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "first", ",", "last", ","] := by decide +kernel

private theorem lexPiece12 : SourceBridge.expectedTokens "Ordinal, Named, Seen);" =
    ["ordinal", ",", "named", ",", "seen", ")", ";"] := by decide +kernel

private theorem lexPiece13 : SourceBridge.expectedTokens "Tail : constant Input_Result := Input_Tail_Model (Text, Context, Cursor, Facts, Catalog, Head, Policy, Initials, First, Last, Ordinal," =
    ["tail", ":", "constant", "input_result", ":=", "input_tail_model", "(", "text", ",", "context", ",", "cursor", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "first", ",", "last", ",", "ordinal", ","] := by decide +kernel

private theorem lexPiece14 : SourceBridge.expectedTokens "Named, Seen, Reads) with Ghost => Static;" =
    ["named", ",", "seen", ",", "reads", ")", "with", "ghost", "=>", "static", ";"] := by decide +kernel

private theorem lexPiece15 : SourceBridge.expectedTokens "begin if Step.After = 0 then pragma Assert (Static => Expected = Tail and then Tail = Invalid_Input); return Invalid_Input; end if;" =
    ["begin", "if", "step", ".", "after", "=", "0", "then", "pragma", "assert", "(", "static", "=>", "expected", "=", "tail", "and", "then", "tail", "=", "invalid_input", ")", ";", "return", "invalid_input", ";", "end", "if", ";"] := by decide +kernel

private theorem lexPiece16 : SourceBridge.expectedTokens "declare Combined : constant Scalar_Expressions.Read_Effect := Scalar_Expressions.Union_Reads (Reads, Step.Reads);" =
    ["declare", "combined", ":", "constant", "scalar_expressions", ".", "read_effect", ":=", "scalar_expressions", ".", "union_reads", "(", "reads", ",", "step", ".", "reads", ")", ";"] := by decide +kernel

private theorem lexPiece17 : SourceBridge.expectedTokens "begin if Ordinal = Last then pragma Assert (Static => Tail = (Step.After, Combined)); return (Step.After, Combined); end if;" =
    ["begin", "if", "ordinal", "=", "last", "then", "pragma", "assert", "(", "static", "=>", "tail", "=", "(", "step", ".", "after", ",", "combined", ")", ")", ";", "return", "(", "step", ".", "after", ",", "combined", ")", ";", "end", "if", ";"] := by decide +kernel

private theorem lexPiece18 : SourceBridge.expectedTokens "declare Updated : constant Function_Input_Set := Mark_Input (Seen, Step.Selected);" =
    ["declare", "updated", ":", "constant", "function_input_set", ":=", "mark_input", "(", "seen", ",", "step", ".", "selected", ")", ";"] := by decide +kernel

private theorem lexPiece19 : SourceBridge.expectedTokens "Next : constant Input_Result := Input_Tail_Model (Text, Context, Step.After, Facts, Catalog, Head, Policy, Initials, First, Last," =
    ["next", ":", "constant", "input_result", ":=", "input_tail_model", "(", "text", ",", "context", ",", "step", ".", "after", ",", "facts", ",", "catalog", ",", "head", ",", "policy", ",", "initials", ",", "first", ",", "last", ","] := by decide +kernel

private theorem lexPiece20 : SourceBridge.expectedTokens "Ordinal + 1, Step.Named, Updated, Combined) with Ghost => Static;" =
    ["ordinal", "+", "1", ",", "step", ".", "named", ",", "updated", ",", "combined", ")", "with", "ghost", "=>", "static", ";"] := by decide +kernel

private theorem lexPiece21 : SourceBridge.expectedTokens "begin pragma Assert (Static => Tail = Next);" =
    ["begin", "pragma", "assert", "(", "static", "=>", "tail", "=", "next", ")", ";"] := by decide +kernel

private theorem lexPiece22 : SourceBridge.expectedTokens "end; end; end; end loop; return Invalid_Input; end Read_Many_Inputs;" =
    ["end", ";", "end", ";", "end", ";", "end", "loop", ";", "return", "invalid_input", ";", "end", "read_many_inputs", ";"] := by decide +kernel

private theorem lexPiece23 : SourceBridge.expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Catalog : Function_Catalog; Head : Function_Head; Policy : Input_Policy; Initials : Array_Bindings.Element_Array; First, Last : Functions.Formal_Index) return Input_Result" =
    ["(", "text", ":", "string", ";", "context", ":", "body_context", ";", "position", ":", "literal_position", ";", "facts", ":", "scalar_flow", ";", "catalog", ":", "function_catalog", ";", "head", ":", "function_head", ";", "policy", ":", "input_policy", ";", "initials", ":", "array_bindings", ".", "element_array", ";", "first", ",", "last", ":", "functions", ".", "formal_index", ")", "return", "input_result"] := by decide +kernel

private theorem lexPiece24 : SourceBridge.expectedTokens "(Seen : Function_Input_Set; Slot : Functions.Formal_Index) return Function_Input_Set" =
    ["(", "seen", ":", "function_input_set", ";", "slot", ":", "functions", ".", "formal_index", ")", "return", "function_input_set"] := by decide +kernel

private theorem lexPiece25 : SourceBridge.expectedTokens "Seen with delta Slot => True" =
    ["seen", "with", "delta", "slot", "=>", "true"] := by decide +kernel

theorem checkedLoopFragment : LoopChecked loopFragment where
  markHeader := by
    rw [lexPiece24]
    decide +kernel
  markBody := by
    rw [lexPiece25]
    decide +kernel
  signature := by
    rw [loopHeader, lexPiece23]
    decide +kernel
  body := by
    simp only [loopTokens, updates, List.flatMap_cons, List.flatMap_nil, Update.render,
      lexPiece0, lexPiece1, lexPiece2, lexPiece3, lexPiece4, lexPiece5,
      lexPiece6, lexPiece7, lexPiece8, lexPiece9, lexPiece10, lexPiece11,
      lexPiece12, lexPiece13, lexPiece14, lexPiece15, lexPiece16, lexPiece17,
      lexPiece18, lexPiece19, lexPiece20, lexPiece21, lexPiece22]
    decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.NativeArguments
