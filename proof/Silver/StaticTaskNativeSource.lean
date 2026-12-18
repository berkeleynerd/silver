module

public import Silver.StaticTaskNative
public import Silver.ScalarWorkerReaderSource
public import Silver.StaticTasksSpecCertificate
public import Silver.StaticTasksBodyCertificate
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Native
open PackageBindings Reader ApplicationPackageNames
open Silver.SourceBridge (expectedTokens)

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- The original declaration loop has two slots. A return on the first
footer leaves the second one inactive. Otherwise the second footer is
mandatory. Both loops use the same semicolon and closing keyword. -/
structure Declaration where
  declareTask : Token
  punctuation : Token
  footer : Token

def declaration : Declaration := ⟨.keyword "task", .mark ';', .keyword "end"⟩

def Declaration.closes (t : Declaration) (text : Source) (pos : Nat) (unitName : NameSpan) : Bool :=
  let name := identifier text (Token.take text pos t.footer)
  sameName (metadataText text) name unitName &&
    Reader.next text (Token.take text name.after t.punctuation) == text.length + 1

def Declaration.eval (t : Declaration) (text : Source) (start : Nat) (info : Metadata) : List NameSpan :=
  let owner : NameSpan := ⟨info.nameFirst, info.nameAfter⟩
  let first := identifier text (Token.take text start t.declareTask)
  let p := Token.take text first.after t.punctuation
  let second := identifier text (Token.take text p t.declareTask)
  chooseDeclarations text info first second (t.closes text p owner)
    (t.closes text (Token.take text second.after t.punctuation) owner)

theorem declared_eq (text : Source) (start : Nat) (info : Metadata) :
    declaration.eval text start info = declarations text start info := by
  simp only [declaration, Declaration.eval, Declaration.closes, Token.take, declarations, footer]

/-- Fixed tokens include the lexical helper implementations, order of
guards, all empty returns and both loop bounds. Variable operands below
are rendered by the executable operations checked on the full domain. -/
def specification (limit : Nat) : List String :=
  [
    "with", "silver_output_lexical", ";", "with", "silver_package_bindings", ";", "package", "silver_static_tasks", "with", "spark_mode", "=>", "on",
    "is", "package", "packages", "renames", "silver_package_bindings", ";", "use", "silver_output_lexical", ";", "subtype", "worker_count", "is",
    "natural", "range"] ++
  ["0", "..", toString limit, ";"] ++
  [
    "subtype", "worker_index", "is", "worker_count", "range"] ++
  ["1", "..", toString limit, ";"] ++
  [
    "type", "periodic_sites", "is", "record", "period_ms", ":", "natural", ":=", "0", ";",
    "milliseconds", ",", "margin_minus", ",", "seconds", ",", "period_minus", ",", "addition", ":",
    "literal_position", ":=", "0", ";", "end", "record", ";"] ++
  ScalarReader.sitesType ++
  [
    "type", "worker", "is", "record", "declaration", ",", "completion", ",", "closing", ":", "packages", ".",
    "name_span", ":=", "packages", ".", "no_name", ";", "object_name", ",", "operation_name", ":", "packages", ".",
    "name_span", ":=", "packages", ".", "no_name", ";", "target", ":", "packages", ".", "routine_count_type", ":=",
    "0", ";", "timing", ":", "periodic_sites", ";", "scalar", ":", "scalar_sites", ";",
    "end", "record", ";", "type", "worker_array", "is", "array", "(", "worker_index", ")",
    "of", "worker", ";", "type", "topology", "is", "record", "count", ":", "worker_count", ":=", "0",
    ";", "items", ":", "worker_array", ":=", "(", "others", "=>", "(", "others", "=>", "<",
    ">", ")", ")", ";", "end", "record", ";", "empty", ":", "constant", "topology", ":=",
    "(", "others", "=>", "<", ">", ")", ";"] ++
  expectedTokens "function Task_Context (Text : String; Start : Cursor) return Cursor with Global => null," ++
  expectedTokens "Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length" ++
  expectedTokens "and then Start <= Text'Last + 1, Post => Task_Context'Result in Start .. Text'Last + 1;" ++
  ["function", "declarations", "(", "text", ":",
    "string", ";", "start", ":", "literal_position", ";", "info", ":", "packages", ".", "metadata", ")",
    "return", "topology", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first",
    "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "packages", ".",
    "max_source_length", ",", "post", "=>", "(", "if", "declarations", "'", "result", ".", "count", "=",
    "0", "then", "declarations", "'", "result", "=", "empty", "else", "(", "for", "all", "i",
    "in", "1", "..", "declarations", "'", "result", ".", "count", "=>", "packages", ".", "valid_name",
    "(", "text", ",", "declarations", "'", "result", ".", "items", "(", "i", ")", ".",
    "declaration", ")", ")", ")", ";", "function", "completions", "(", "text", ":", "string", ";",
    "start", ":", "literal_position", ";", "info", ":", "packages", ".", "metadata", ";", "declared", ":",
    "topology", ";", "periodic", ":", "boolean", ":=", "false", ")", "return", "topology", "with", "global", "=>", "null", ",", "pre", "=>", "text",
    "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..",
    "packages", ".", "max_source_length", ",", "post", "=>", "(", "if", "completions", "'", "result", ".",
    "count", "=", "0", "then", "completions", "'", "result", "=", "empty", "else", "completions", "'",
    "result", ".", "count", "=", "declared", ".", "count", "and", "then", "(", "for", "all",
    "i", "in", "1", "..", "completions", "'", "result", ".", "count", "=>", "completions", "'",
    "result", ".", "items", "(", "i", ")", ".", "target", "in", "1", "..", "info",
    ".", "protected_routine_count", ")", ")", ";"] ++
  ScalarReader.specification ++ ["end", "silver_static_tasks", ";"]

def periodicGuard : List String :=
  expectedTokens "(Periodic and then (Declared.Count /= Info.Protected_Routine_Count" ++
  expectedTokens "or else (Declared.Count = 2 and then" ++
  render "Info.Routines (2).Spec_First" [.keyword "entry"] ++ expectedTokens "not in Text'Range)" ++
  expectedTokens "or else not Unhidden (Text, (Info.Name_First, Info.Name_After))" ++
  expectedTokens "or else not Unhidden (Text, Info.Protected_Object)" ++
  expectedTokens "or else (for some I in 1 .. Declared.Count => not Unhidden (Text, Declared.Items (I).Declaration))))"

def commonPre : List String :=
  expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Packages.Max_Source_Length"

def realTimeBody : List String :=
  expectedTokens "begin return" ++ render "Position" [.keyword "ada", .mark '.', .keyword "real_time"] ++
  expectedTokens "; end Real_Time;"

def taskContextBody : List String :=
  expectedTokens "After : constant Literal_Position :=" ++ render "Start" [.keyword "with", .realTime, .mark ';'] ++
  expectedTokens "; begin return (if After in Start + 1 .. Text'Last + 1 then After else Start); end Task_Context;"

def pairBody : List String :=
  expectedTokens "P : constant Literal_Position := Next (Text, Position); begin" ++
  expectedTokens "return (if P in 1 .. Text'Last - 1 and then Text (P) = Lead and then Text (P + 1) = '='" ++
  expectedTokens "then P + 2 else 0); end Pair;"

def unhiddenBody : List String :=
  expectedTokens "Packages.Valid_Name (Text, Name)" ++
  expectedTokens "and then not Name_Is (Text, Name.First, Name.After, \"ada\")" ++
  expectedTokens "and then not Name_Is (Text, Name.First, Name.After, \"period\")" ++
  expectedTokens "and then not Name_Is (Text, Name.First, Name.After, \"next\")"

def decimalBody : List String :=
  expectedTokens "First : constant Literal_Position := Next (Text, Position);" ++
  expectedTokens "Number : Silver_Scalar_Literals.Literal_Result; begin" ++
  expectedTokens "if First not in Text'Range or else Text (First) not in '1' .. '9' then" ++
  expectedTokens "return Silver_Scalar_Literals.Invalid; end if;" ++
  expectedTokens "Number := Silver_Scalar_Literals.Read_Integer (Text, First);" ++
  expectedTokens "if Number.After = 0 or else Number.After > First + 10" ++
  expectedTokens "or else Number.Value not in 1 .. 2_147_483_647" ++
  expectedTokens "or else (for some I in First .. Number.After - 1 => Text (I) not in '0' .. '9')" ++
  expectedTokens "then return Silver_Scalar_Literals.Invalid; end if; return Number; end Decimal;"

def helpers : List String :=
  expectedTokens "function Real_Time (Text : String; Position : Literal_Position) return Literal_Position" ++
  commonPre ++ ["is"] ++ realTimeBody ++
  expectedTokens "function Task_Context (Text : String; Start : Cursor) return Cursor is" ++ taskContextBody ++
  expectedTokens "function Pair (Text : String; Position : Literal_Position; Lead : Character) return Literal_Position" ++
  commonPre ++ ["is"] ++ pairBody ++
  expectedTokens "function Unhidden (Text : String; Name : Span) return Boolean is (" ++ unhiddenBody ++
  expectedTokens ") with Global => null;" ++
  expectedTokens "function Decimal (Text : String; Position : Literal_Position) return Silver_Scalar_Literals.Literal_Result" ++
  commonPre ++ expectedTokens ", Post => Decimal'Result.Value in 0 .. 2_147_483_647 is" ++ decimalBody ++
  expectedTokens "type Worker_Prefix is record After : Literal_Position := 0; Timing : Periodic_Sites; end record;" ++
  expectedTokens "function Read_Prefix (Text : String; Position : Literal_Position; Periodic : Boolean)" ++
  expectedTokens "return Worker_Prefix" ++ commonPre ++ ["is"] ++ plan.render

def implementation (limit : Nat) (syntaxTree : Declaration) (query : Lookup)
    (iteration : Loop) : List String :=
  [
    "with", "silver_scalar_literals", ";",
    "package", "body", "silver_static_tasks", "with", "spark_mode", "=>", "on", "is", "use", "type", "packages", ".",
    "name_span", ";", "use", "type", "packages", ".", "routine_kind", ";", "subtype", "span", "is", "packages",
    ".", "name_span", ";", "function", "next", "(", "text", ":", "string", ";", "position", ":",
    "literal_position", ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text",
    "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..",
    "packages", ".", "max_source_length", ",", "post", "=>", "next", "'", "result", "=", "0", "or",
    "else", "next", "'", "result", "in", "position", "..", "text", "'", "last", "+", "1",
    "is", "p", ":", "cursor", ";", "begin", "if", "position", "not", "in", "1", "..",
    "text", "'", "last", "+", "1", "then", "return", "0", ";", "end", "if", ";",
    "p", ":=", "position", ";", "skip_trivia", "(", "text", ",", "p", ")", ";", "return",
    "p", ";", "end", "next", ";", "function", "identifier", "(", "text", ":", "string", ";",
    "position", ":", "literal_position", ")", "return", "span", "with", "global", "=>", "null", ",", "pre",
    "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in",
    "1", "..", "packages", ".", "max_source_length", ",", "post", "=>", "identifier", "'", "result", "=",
    "packages", ".", "no_name", "or", "else", "(", "identifier", "'", "result", ".", "first", "in",
    "1", "..", "text", "'", "last", "and", "then", "identifier", "'", "result", ".", "after",
    "in", "identifier", "'", "result", ".", "first", "+", "1", "..", "text", "'", "last",
    "+", "1", ")", "is", "first", ":", "constant", "literal_position", ":=", "next", "(", "text",
    ",", "position", ")", ";", "last", ":", "cursor", ";", "found", ":", "boolean", ";",
    "begin", "if", "first", "=", "0", "then", "return", "packages", ".", "no_name", ";", "end",
    "if", ";", "last", ":=", "first", ";", "match_identifier", "(", "text", ",", "last", ",",
    "found", ")", ";", "return", "(", "if", "found", "then", "(", "first", ",", "last",
    ")", "else", "packages", ".", "no_name", ")", ";", "end", "identifier", ";", "function", "word",
    "(", "text", ":", "string", ";", "position", ":", "literal_position", ";", "expected", ":", "string",
    ")", "return", "literal_position", "with", "global", "=>", "null", ",", "pre", "=>", "text", "'",
    "first", "=", "1", "and", "then", "text", "'", "length", "in", "1", "..", "packages",
    ".", "max_source_length", "and", "then", "expected", "'", "first", "=", "1", "and", "then", "expected",
    "'", "length", "in", "1", "..", "16", "is", "name", ":", "constant", "span", ":=",
    "identifier", "(", "text", ",", "position", ")", ";", "begin", "return", "(", "if", "name",
    ".", "first", "/=", "0", "and", "then", "name_is", "(", "text", ",", "name", ".",
    "first", ",", "name", ".", "after", ",", "expected", ")", "then", "name", ".", "after",
    "else", "0", ")", ";", "end", "word", ";", "function", "mark", "(", "text", ":",
    "string", ";", "position", ":", "literal_position", ";", "expected", ":", "character", ")", "return", "literal_position",
    "with", "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1",
    "and", "then", "text", "'", "length", "in", "1", "..", "packages", ".", "max_source_length", "is",
    "p", ":", "constant", "literal_position", ":=", "next", "(", "text", ",", "position", ")", ";",
    "begin", "return", "(", "if", "p", "in", "text", "'", "range", "and", "then", "text",
    "(", "p", ")", "=", "expected", "then", "p", "+", "1", "else", "0", ")",
    ";", "end", "mark", ";", "function", "footer", "(", "text", ":", "string", ";", "position",
    ":", "literal_position", ";", "unit_name", ":", "span", ")", "return", "boolean", "with", "global", "=>",
    "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text",
    "'", "length", "in", "1", "..", "packages", ".", "max_source_length", "is", "name", ":", "constant",
    "span", ":=", "identifier", "(", "text", ","] ++
  Native.render "Position" [syntaxTree.footer] ++
  [
    ")", ";", "begin", "return", "packages", ".", "same_name", "(", "text", ",", "name", ",",
    "unit_name", ")", "and", "then", "next", "(", "text", ","] ++
  Native.render "Name.After" [syntaxTree.punctuation] ++
  [
    ")", "=", "text", "'", "last", "+", "1", ";", "end", "footer", ";", "function",
    "allowed", "(", "text", ":", "string", ";", "name", ",", "unit_name", ",", "object_name", ":",
    "span", ")", "return", "boolean", "is", "(", "packages", ".", "valid_name", "(", "text", ",",
    "name", ")", "and", "then", "not", "forbidden_name", "(", "text", ",", "name", ".", "first",
    ",", "name", ".", "after", ")", "and", "then", "not", "packages", ".", "same_name", "(",
    "text", ",", "name", ",", "unit_name", ")", "and", "then", "not", "packages", ".", "same_name",
    "(", "text", ",", "name", ",", "object_name", ")", "and", "then", "not", "name_is", "(",
    "text", ",", "name", ".", "first", ",", "name", ".", "after", ",", "\"boolean\"", ")",
    "and", "then", "not", "name_is", "(", "text", ",", "name", ".", "first", ",", "name",
    ".", "after", ",", "\"integer\"", ")", "and", "then", "not", "name_is", "(", "text", ",",
    "name", ".", "first", ",", "name", ".", "after", ",", "\"true\"", ")", "and", "then",
    "not", "name_is", "(", "text", ",", "name", ".", "first", ",", "name", ".", "after",
    ",", "\"false\"", ")", ")", "with", "global", "=>", "null", ";", "function", "declarations", "(",
    "text", ":", "string", ";", "start", ":", "literal_position", ";", "info", ":", "packages", ".",
    "metadata", ")", "return", "topology", "is", "unit_name", ":", "constant", "span", ":=", "(", "info",
    ".", "name_first", ",", "info", ".", "name_after", ")", ";", "result", ":", "topology", ";",
    "p", ":", "literal_position", ":=", "start", ";", "name", ":", "span", ";", "begin", "if",
    "info", ".", "export_count", "/=", "0", "or", "else", "info", ".", "protected_routine_count", "=", "0",
    "or", "else", "info", ".", "protected_routine_count", "/=", "info", ".", "routine_count", "or", "else", "not",
    "packages", ".", "valid_name", "(", "text", ",", "info", ".", "protected_object", ")", "then", "return",
    "empty", ";", "end", "if", ";", "for", "i", "in", "worker_index", "loop", "name", ":=",
    "identifier", "(", "text", ","] ++
  Native.render "P" [syntaxTree.declareTask] ++
  [
    ")", ";", "if", "not", "allowed", "(", "text", ",", "name", ",", "unit_name", ",",
    "info", ".", "protected_object", ")", "or", "else", "("] ++
  ["i", "=", toString limit, "and", "then"] ++
  [
    "packages", ".", "same_name", "(", "text", ",", "name", ",", "result", ".", "items", "(",
    "1", ")", ".", "declaration", ")", ")", "then", "return", "empty", ";", "end", "if",
    ";", "result", ".", "items", "(", "i", ")", ".", "declaration", ":=", "name", ";",
    "result", ".", "count", ":=", "i", ";", "p", ":="] ++
  Native.render "Name.After" [syntaxTree.punctuation] ++
  [
    ";", "if", "footer", "(", "text", ",", "p", ",", "unit_name", ")", "then", "return",
    "result", ";", "end", "if", ";", "end", "loop", ";", "return", "empty", ";", "end",
    "declarations", ";", "function", "resolve", "(", "text", ":", "string", ";", "name", ":", "span",
    ";", "info", ":", "packages", ".", "metadata", ")", "return", "packages", ".", "routine_count_type", "with",
    "global", "=>", "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and",
    "then", "text", "'", "length", "in", "1", "..", "packages", ".", "max_source_length", ",", "post",
    "=>", "resolve", "'", "result", "<=", "info", ".", "protected_routine_count", "is"] ++
  query.render ++ helpers ++
  [
    "function", "completions", "(", "text", ":", "string", ";", "start", ":", "literal_position", ";", "info",
    ":", "packages", ".", "metadata", ";", "declared", ":", "topology", ";",
    "periodic", ":", "boolean", ":=", "false", ")", "return", "topology", "is",
    "result", ":", "topology", ";", "p", ":", "literal_position", ":=", "start", ";", "item", ":",
    "worker", ";", "head", ":", "worker_prefix", ";", "timed", ":", "boolean", ";", "begin", "if", "declared", ".", "count", "=", "0", "or", "else", "info",
    ".", "completed", "/=", "info", ".", "protected_routine_count", "or", "else", "info", ".", "routine_count", "/=",
    "info", ".", "protected_routine_count", "or", "else", "info", ".", "state_count", "/=", "info", ".", "protected_state_count",
    "or", "else"] ++ periodicGuard ++ [
    "then", "return", "empty", ";", "end", "if", ";", "for", "i", "in", "1", "..",
    "declared", ".", "count", "loop", "pragma", "loop_invariant", "(", "for", "all", "j", "in", "1",
    "..", "i", "-", "1", "=>", "result", ".", "items", "(", "j", ")", ".",
    "target", "in", "1", "..", "info", ".", "protected_routine_count", ")", ";"] ++
  iteration.render ++
  [
    "end", "loop", ";", "if", "not", "footer", "(", "text", ",", "p", ",", "(",
    "info", ".", "name_first", ",", "info", ".", "name_after", ")", ")", "then", "return", "empty",
    ";", "end", "if", ";", "result", ".", "count", ":=", "declared", ".", "count", ";",
    "return", "result", ";", "end", "completions", ";"] ++
  ScalarReader.grammar.render ++ ["end", "silver_static_tasks", ";"]

theorem specification_checked :
    Silver.Source.lex Silver.Source.staticTasksSpec = some (specification 2) := by
  rw [Silver.Source.staticTasksSpecTokens_correct]
  kernel_exact (Eq.refl (some Silver.Source.staticTasksSpecTokens))

theorem implementation_checked :
    Silver.Source.lex Silver.Source.staticTasksBody = some (implementation 2 declaration lookup loop) := by
  rw [Silver.Source.staticTasksBodyTokens_correct]
  kernel_exact (Eq.refl (some Silver.Source.staticTasksBodyTokens))

theorem accepted {periodic text info start ds workers}
    (execution : loop.run periodic text info ds start = some workers) :
    workers.map Worker.declaration = ds ∧ ∀ w ∈ workers, Target text info w := by
  rw [run_eq] at execution
  exact bodies_sound execution

end Silver.Packages.ProtectedObjects.StaticTasks.Native
