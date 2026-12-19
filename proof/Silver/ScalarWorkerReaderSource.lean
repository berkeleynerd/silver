module

public import Silver.ScalarWorkerReader
public import Silver.StaticTaskNative

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader

def sitesType : List String :=
  ["type", "scalar_sites", "is", "record"] ++
  ["request", ",", "candidate", ",", "take_actual", ",", "assignment_target", ":", "packages", ".",
    "name_span", ":=", "packages", ".", "no_name", ";"] ++
  ["function_name", ",", "function_actual", ":", "packages", ".", "name_span", ":=", "packages", ".",
    "no_name", ";"] ++
  ["publish_object", ",", "publish_name", ",", "publish_actual", ":", "packages", ".", "name_span", ":=",
    "packages", ".", "no_name", ";"] ++
  ["end", "record", ";"]

def pre : List String :=
  ["with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then",
    "text", "'", "length", "in", "1", "..", "packages", ".", "max_source_length"]

def declareHeader : List String :=
  ["function", "scalar_declarations"] ++
  ["(", "text", ":", "string", ";", "start", ":", "literal_position", ";", "info", ":", "packages", ".",
    "metadata", ")", "return", "topology"]

def completeHeader : List String :=
  ["function", "scalar_completions", "(", "text", ":", "string", ";", "start", ":", "literal_position",
    ";", "info", ":", "packages", ".", "metadata", ";"] ++
  ["declared", ":", "topology", ")", "return", "topology"]

def specification : List String :=
  declareHeader ++ pre ++
  [",", "post", "=>", "scalar_declarations", "'", "result", "=", "empty", "or", "else"] ++
  ["(", "scalar_declarations", "'", "result", ".", "count", "=", "2", "and", "then", "(", "for", "all",
    "i", "in", "worker_index", "=>"] ++
  ["packages", ".", "valid_name", "(", "text", ",", "scalar_declarations", "'", "result", ".", "items",
    "(", "i", ")", ".", "declaration", ")", ")", ")", ";"] ++
  completeHeader ++ pre ++
  [",", "post", "=>", "scalar_completions", "'", "result", "=", "empty", "or", "else"] ++
  ["(", "scalar_completions", "'", "result", ".", "count", "=", "2", "and", "then", "info", ".",
    "protected_routine_count", "=", "3"] ++
  ["and", "then", "scalar_completions", "'", "result", ".", "items", "(", "1", ")", ".", "target", "/="] ++
  ["scalar_completions", "'", "result", ".", "items", "(", "2", ")", ".", "target", "and", "then", "(",
    "for", "all", "i", "in", "worker_index", "=>"] ++
  ["scalar_completions", "'", "result", ".", "items", "(", "i", ")", ".", "target", "in", "1", "..", "2",
    ")", ")", ";"]

/-- Each of the two returned declaration names comes from its own task
keyword. The footer, including EOF, is required after the second semicolon. -/
def Grammar.renderDeclarations (g : Grammar) : List String :=
  declareHeader ++
  ["is", "unit_name", ":", "constant", "span", ":=", "(", "info", ".", "name_first", ",", "info", ".",
    "name_after", ")", ";"] ++
  ["first", ":", "constant", "span", ":=", "identifier", "(", "text", ","] ++ Native.render "Start" g.task ++
  [")", ";", "second", ":", "constant", "span", ":=", "identifier", "(", "text", ","] ++
  Native.render "First.After" (g.separator ++ g.task) ++
  [")", ";", "result", ":", "topology", ";", "begin", "if", "info", ".", "protected_routine_count", "/=",
    "3", "or", "else", "info", ".", "routine_count", "/=", "4"] ++
  ["or", "else", "not", "allowed", "(", "text", ",", "first", ",", "unit_name", ",", "info", ".",
    "protected_object", ")"] ++
  ["or", "else", "not", "allowed", "(", "text", ",", "second", ",", "unit_name", ",", "info", ".",
    "protected_object", ")"] ++
  ["or", "else", "packages", ".", "same_name", "(", "text", ",", "first", ",", "second", ")"] ++
  ["or", "else", "packages", ".", "same_name", "(", "text", ",", "first", ",", "info", ".", "routines",
    "(", "4", ")", ".", "spec_name", ")"] ++
  ["or", "else", "packages", ".", "same_name", "(", "text", ",", "second", ",", "info", ".", "routines",
    "(", "4", ")", ".", "spec_name", ")"] ++
  ["or", "else", "not", "footer", "(", "text", ","] ++ Native.render "Second.After" g.separator ++
  [",", "unit_name", ")", "then", "return", "empty", ";", "end", "if", ";", "result", ".", "count", ":=",
    "2", ";"] ++
  ["result", ".", "items", "(", "1", ")", ".", "declaration", ":=", "first", ";", "result", ".", "items",
    "(", "2", ")", ".", "declaration", ":=", "second", ";"] ++
  ["return", "result", ";", "end", "scalar_declarations", ";"]

def Grammar.renderBlock (g : Grammar) : List String :=
  ["function", "loop_free_block", "(", "text", ":", "string", ";", "item", ":", "packages", ".",
    "routine", ")", "return", "boolean"] ++ pre ++
  ["is", "p", ":", "literal_position", ":=", "item", ".", "body_first", ";", "name", ":", "span", ";",
    "block", ":", "boolean", ":=", "false", ";", "begin"] ++
  ["if", "p", "=", "0", "or", "else", "item", ".", "body_after", ">", "text", "'", "last", "+", "1",
    "then", "return", "false", ";", "end", "if", ";"] ++
  ["while", "p", "<", "item", ".", "body_after", "loop", "pragma", "loop_invariant", "(", "p", ">", "0",
    ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "p", ")", ";"] ++
  ["skip_trivia", "(", "text", ",", "p", ")", ";", "exit", "when", "p", ">=", "item", ".", "body_after",
    ";", "name", ":=", "identifier", "(", "text", ",", "p", ")", ";"] ++
  ["if", "name", ".", "first", "/=", "0", "and", "then", "name", ".", "after", ">", "p", "then", "if",
    "name_is", "(", "text", ",", "name", ".", "first", ",", "name", ".", "after", ","] ++
  ["\"" ++ g.loopWord ++ "\""] ++ [")", "then", "return", "false", ";", "end", "if", ";"] ++
  ["if", "name_is", "(", "text", ",", "name", ".", "first", ",", "name", ".", "after", ","] ++
  ["\"" ++ g.blockWord ++ "\""] ++
  [")", "then", "block", ":=", "true", ";", "end", "if", ";", "p", ":=", "name", ".", "after", ";",
    "else", "p", ":=", "p", "+", "1", ";", "end", "if", ";"] ++
  ["end", "loop", ";", "return", "block", ";", "end", "loop_free_block", ";"]

def privateFrame : List String :=
  ["function", "private_name", "(", "text", ":", "string", ";", "name", ":", "span", ";", "info", ":",
    "packages", ".", "metadata", ";"] ++
  ["declared", ":", "topology", ")", "return", "boolean", "is"] ++
  ["(", "allowed", "(", "text", ",", "name", ",", "(", "info", ".", "name_first", ",", "info", ".",
    "name_after", ")", ",", "info", ".", "protected_object", ")"] ++
  ["and", "then", "not", "packages", ".", "same_name", "(", "text", ",", "name", ",", "info", ".",
    "routines", "(", "4", ")", ".", "spec_name", ")"] ++
  ["and", "then", "not", "packages", ".", "same_name", "(", "text", ",", "name", ",", "declared", ".",
    "items", "(", "1", ")", ".", "declaration", ")"] ++
  ["and", "then", "not", "packages", ".", "same_name", "(", "text", ",", "name", ",", "declared", ".",
    "items", "(", "2", ")", ".", "declaration", ")", ")", "with", "global", "=>", "null", ";"] ++
  ["type", "scalar_body_result", "is", "record", "item", ":", "worker", ";", "after", ":",
    "literal_position", ":=", "0", ";", "end", "record", ";"] ++
  ["invalid_scalar_body", ":", "constant", "scalar_body_result", ":=", "(", "others", "=>", "<", ">", ")",
    ";"]

def invalid : List String := ["then", "return", "invalid_scalar_body", ";", "end", "if", ";"]

def Grammar.renderVariables (g : Grammar) : List String :=
  ["p", ":="] ++ Native.render "Item.Completion.After" g.intro ++
  [";", "if"] ++ Native.render "P" g.probe ++
  ["/=", "0", "then", "item", ".", "target", ":=", "1", ";", "else", "item", ".", "target", ":=", "2", ";"] ++
  ["sites", ".", "request", ":=", "identifier", "(", "text", ",", "p", ")", ";", "p", ":="] ++
  Native.render "Sites.Request.After" g.localType ++
  [";", "sites", ".", "candidate", ":=", "identifier", "(", "text", ",", "p", ")", ";", "p", ":="] ++
  Native.render "Sites.Candidate.After" g.localType ++
  [";", "if", "not", "private_name", "(", "text", ",", "sites", ".", "request", ",", "info", ",",
    "declared", ")"] ++
  ["or", "else", "not", "private_name", "(", "text", ",", "sites", ".", "candidate", ",", "info", ",",
    "declared", ")"] ++
  ["or", "else", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "request", ",", "sites",
    ".", "candidate", ")"] ++ invalid ++
  ["end", "if", ";"]

def Grammar.renderCalls (g : Grammar) : List String :=
  ["p", ":=", "item", ".", "operation_name", ".", "after", ";", "if", "item", ".", "target", "=", "2",
    "then"] ++
  ["sites", ".", "take_actual", ":=", "identifier", "(", "text", ","] ++ Native.render "P" g.actual ++
  [")", ";", "p", ":="] ++ Native.render "Sites.Take_Actual.After" g.nextStatement ++
  [";", "sites", ".", "assignment_target", ":=", "identifier", "(", "text", ",", "p", ")", ";"] ++
  ["sites", ".", "function_name", ":=", "identifier", "(", "text", ","] ++
  Native.render "Sites.Assignment_Target.After" g.assign ++
  [")", ";", "sites", ".", "function_actual", ":=", "identifier", "(", "text", ","] ++
  Native.render "Sites.Function_Name.After" g.actual ++
  [")", ";", "p", ":="] ++ Native.render "Sites.Function_Actual.After" g.nextStatement ++
  [";", "sites", ".", "publish_object", ":=", "identifier", "(", "text", ",", "p", ")", ";"] ++
  ["sites", ".", "publish_name", ":=", "identifier", "(", "text", ","] ++
  Native.render "Sites.Publish_Object.After" g.selector ++
  [")", ";", "sites", ".", "publish_actual", ":=", "identifier", "(", "text", ","] ++
  Native.render "Sites.Publish_Name.After" g.actual ++
  [")", ";", "p", ":="] ++ Native.render "Sites.Publish_Actual.After" g.finishActual ++
  [";", "if", "not", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "take_actual", ",",
    "sites", ".", "request", ")"] ++
  ["or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "assignment_target",
    ",", "sites", ".", "candidate", ")"] ++
  ["or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "function_name",
    ",", "info", ".", "routines", "(", "4", ")", ".", "spec_name", ")"] ++
  ["or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "function_actual",
    ",", "sites", ".", "request", ")"] ++
  ["or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "publish_object",
    ",", "info", ".", "protected_object", ")"] ++
  ["or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "publish_name", ",",
    "info", ".", "routines", "(", "3", ")", ".", "spec_name", ")"] ++
  ["or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "sites", ".", "publish_actual",
    ",", "sites", ".", "candidate", ")"] ++ invalid ++
  ["item", ".", "scalar", ":=", "sites", ";", "end", "if", ";"]

def Grammar.renderBody (g : Grammar) : List String :=
  ["function", "scalar_body", "(", "text", ":", "string", ";", "start", ":", "literal_position", ";",
    "info", ":", "packages", ".", "metadata", ";"] ++
  ["declared", ":", "topology", ";", "index", ":", "worker_index", ")", "return", "scalar_body_result"] ++
    pre ++
  [",", "post", "=>", "scalar_body", "'", "result", ".", "after", "=", "0", "or", "else", "scalar_body",
    "'", "result", ".", "item", ".", "target", "in", "1", "..", "2"] ++
  ["is", "item", ":", "worker", ";", "sites", ":", "scalar_sites", ";", "p", ":", "literal_position",
    ":="] ++
  Native.render "Start" g.head ++
  [";", "begin", "item", ".", "declaration", ":=", "declared", ".", "items", "(", "index", ")", ".",
    "declaration", ";"] ++
  ["item", ".", "completion", ":=", "identifier", "(", "text", ",", "p", ")", ";"] ++
  ["if", "not", "packages", ".", "same_name", "(", "text", ",", "item", ".", "completion", ",", "item",
    ".", "declaration", ")"] ++ invalid ++
  g.renderVariables ++ ["p", ":="] ++ Native.render "P" g.opening ++
  [";", "item", ".", "object_name", ":=", "identifier", "(", "text", ",", "p", ")", ";", "item", ".",
    "operation_name", ":=", "identifier", "(", "text", ","] ++
  Native.render "Item.Object_Name.After" g.selector ++
  [")", ";", "if", "not", "packages", ".", "same_name", "(", "text", ",", "item", ".", "object_name", ",",
    "info", ".", "protected_object", ")"] ++
  ["or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "item", ".", "operation_name",
    ",", "info", ".", "routines", "(", "item", ".", "target", ")", ".", "spec_name", ")"] ++
  invalid ++ g.renderCalls ++ ["p", ":="] ++ Native.render "P" g.finishLoop ++
  [";", "item", ".", "closing", ":=", "identifier", "(", "text", ","] ++ Native.render "P" g.finishTask ++
  [")", ";", "if", "not", "packages", ".", "same_name", "(", "text", ",", "item", ".", "closing", ",",
    "item", ".", "declaration", ")"] ++ invalid ++
  ["return", "(", "item", ","] ++ Native.render "Item.Closing.After" g.separator ++
  [")", ";", "end", "scalar_body", ";"]

def completionBody : List String :=
  completeHeader ++ ["is", "first", ",", "second", ":", "scalar_body_result", ";", "begin"] ++
  ["if", "declared", ".", "count", "/=", "2", "or", "else", "info", ".", "protected_routine_count", "/=",
    "3"] ++
  ["or", "else", "info", ".", "routine_count", "/=", "4", "or", "else", "info", ".", "completed", "/=",
    "4"] ++
  ["or", "else", "not", "loop_free_block", "(", "text", ",", "info", ".", "routines", "(", "4", ")", ")",
    "then", "return", "empty", ";", "end", "if", ";"] ++
  ["first", ":=", "scalar_body", "(", "text", ",", "start", ",", "info", ",", "declared", ",", "1", ")",
    ";"] ++
  ["if", "first", ".", "after", "=", "0", "then", "return", "empty", ";", "end", "if", ";"] ++
  ["second", ":=", "scalar_body", "(", "text", ",", "first", ".", "after", ",", "info", ",", "declared",
    ",", "2", ")", ";"] ++
  ["if", "second", ".", "after", "=", "0", "or", "else", "first", ".", "item", ".", "target", "=",
    "second", ".", "item", ".", "target"] ++
  ["or", "else", "not", "footer", "(", "text", ",", "second", ".", "after", ",", "(", "info", ".",
    "name_first", ",", "info", ".", "name_after", ")", ")"] ++
  ["then", "return", "empty", ";", "end", "if", ";", "return", "(", "2", ",", "(", "first", ".", "item",
    ",", "second", ".", "item", ")", ")", ";", "end", "scalar_completions", ";"]

def Grammar.render (g : Grammar) : List String :=
  g.renderDeclarations ++ g.renderBlock ++ privateFrame ++ g.renderBody ++ completionBody

end Silver.Packages.ProtectedObjects.StaticTasks.ScalarReader
