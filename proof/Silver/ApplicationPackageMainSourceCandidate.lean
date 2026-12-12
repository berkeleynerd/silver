module

public import Silver.ApplicationPackageMainSourceShape
public import Silver.ApplicationPackageMainExpressions
public import Silver.ApplicationPackageBodiesControl
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Initializers.PackageMain.SourceTokens
open ApplicationPackageMain.Native

def decsTokens : List String := [
  "text", ":", "constant", "string", ":=", "sources", ".", "pool", "(", "1", "..", "sources", ".", "used", ")", ";",
  "imported", ":", "constant", "string", ":=", "imported_package", "(", "units", ".", "unit_source", "(", "sources", ",", "units", ".", "main_body",
  ")", ")", ";", "pragma", "assert", "(", "static", "=>", "packages", ".", "valid_metadata", "(", "text", ",", "info", ")",
  ")", ";", "pragma", "assert", "(", "static", "=>", "packages", ".", "valid_name", "(", "text", ",", "(", "info", ".",
  "name_first", ",", "info", ".", "name_after", ")", ")", ")", ";", "pragma", "assert", "(", "static", "=>", "valid_name_state", "(",
  "text", ",", "info", ".", "name_first", ",", "info", ".", "name_after", ")", ")", ";", "pragma", "assert", "(", "static",
  "=>", "info", ".", "units", "(", "units", ".", "main_body", ")", ".", "first", "<=", "text", "'", "last", "+",
  "1", ")", ";", "context_clauses", ":", "constant", "names", ".", "context_result", ":=", "names", ".", "read_context", "(", "text", ",",
  "sources", ".", "units", "(", "units", ".", "main_body", ")", ".", "first", ",", "info", ".", "name_first", ",", "info",
  ".", "name_after", ")", ";", "declaration", ":", "packages", ".", "name_span", ";", "frame", ":", "parser_state", ";", "start", ",",
  "following", ":", "literal_position", ";"]
set_option linter.unusedSimpArgs false in
private theorem decsEq : mainDeclarations.flatMap Declaration.render = decsTokens := by
  simp only [mainDeclarations, Declaration.render, mainAssertions, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
def headTokens : List String := [
  "if", "not", "same_package_spelling", "(", "text", ",", "info", ",", "imported", ")", "or", "else", "context_clauses", ".", "after", "=",
  "0", "then", "return", "invalid_analysis", ";", "end", "if", ";", "declaration", ".", "first", ":=", "skip_at", "(", "text", ",",
  "take_token", "(", "text", ",", "context_clauses", ".", "after", ",", "procedure_keyword", ")", ")", ";", "declaration", ".", "after", ":=",
  "take_token", "(", "text", ",", "declaration", ".", "first", ",", "main_name", ")", ";", "start", ":=", "spark_pragma_after", "(", "text",
  ",", "take_token", "(", "text", ",", "declaration", ".", "after", ",", "is_keyword", ")", ")", ";", "if", "start", "=",
  "0", "then", "return", "invalid_analysis", ";", "end", "if", ";", "frame", ":=", "imported_frame", "(", "text", ",", "exports", ",",
  "info", ",", "start", ")", ";", "if", "context_clauses", ".", "arguments_with", "then", "declare", "bound", ":", "constant", "parser_state", ":=",
  "argument_at", "(", "text", ",", "frame", ")", ";", "begin", "if", "bound", ".", "position", "/=", "0", "then", "frame",
  ":=", "bound", ";", "end", "if", ";", "end", ";", "end", "if", ";", "if", "frame", ".", "position", "=",
  "0", "then", "return", "invalid_analysis", ";", "end", "if", ";"]
set_option linter.unusedSimpArgs false in
private theorem headEq : header.render = headTokens := by
  simp only [header, startHeader, optionalArgument, Command.list, List.foldr, Command.render.eq_1, Command.render.eq_2, Command.render.eq_3, Command.render.eq_4, Command.render.eq_5, Command.render.eq_6, Command.renderElse.eq_1, Command.renderElse.eq_2, Command.renderElse.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
def readerTokens : List String := [
  "read_declarations", "(", "text", ",", "frame", ",", "frame", ".", "dynamic_first", "/=", "0", ",", "info", ")"]
set_option linter.unusedSimpArgs false in
private theorem readerEq : read.render = readerTokens := by
  simp only [read, Call.render, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
def beginningTokens : List String := [
  "frame", ".", "position", ":=", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")",
  ";", "if", "frame", ".", "position", "=", "0", "then", "return", "invalid_analysis", ";", "end", "if", ";"]
set_option linter.unusedSimpArgs false in
private theorem beginningEq : beginToken.render = beginningTokens := by
  simp only [beginToken, Command.list, List.foldr, Command.render.eq_1, Command.render.eq_2, Command.render.eq_3, Command.render.eq_4, Command.render.eq_5, Command.render.eq_6, Command.renderElse.eq_1, Command.renderElse.eq_2, Command.renderElse.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
def inputsTokens : List String := [
  "context", ":", "constant", "body_context", ":=", "context_of", "(", "(", "frame", ",", "frame", ".", "assigned_in_functions", ",",
  "false", ")", ")", ";", "input", ":", "constant", "application_scan", ":=", "application_of", "(", "body_of", "(", "(",
  "frame", ",", "frame", ".", "assigned_in_functions", ",", "false", ")", ")", ")", ";"]
set_option linter.unusedSimpArgs false in
private theorem inputsEq : bodyInputs.flatMap Declaration.render = inputsTokens := by
  simp only [bodyInputs, bodyDeclarations, List.take, Declaration.render, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
def assertionsTokens : List String := [
  "pragma", "assert", "(", "static", "=>", "valid_state", "(", "text", ",", "frame", ")", ")", ";", "pragma",
  "assert", "(", "static", "=>", "valid_context", "(", "text", ",", "context", ")", ")", ";", "pragma", "assert",
  "(", "static", "=>", "input", ".", "scan", ".", "position", "<=", "text", "'", "last", "+", "1",
  ")", ";", "pragma", "assert", "(", "static", "=>", "input", ".", "scan", ".", "target", "<=", "context",
  ".", "names", ".", "count", ")", ";", "pragma", "assert", "(", "static", "=>", "valid_flow", "(", "context",
  ",", "input", ".", "scan", ".", "facts", ")", ")", ";", "pragma", "assert", "(", "static", "=>",
  "valid_body", "(", "text", ",", "context", ",", "input", ".", "scan", ")", ")", ";", "pragma", "assert",
  "(", "static", "=>", "functions", ".", "valid_metadata", "(", "text", ",", "frame", ".", "functions", ")", ")",
  ";", "pragma", "assert", "(", "static", "=>", "procedures", ".", "valid_metadata", "(", "text", ",", "frame", ".",
  "procedures", ")", ")", ";"]
set_option linter.unusedSimpArgs false in
private theorem assertionsEq : bodyAssertions.flatMap (fun test => (ApplicationPackageBodies.Statements.Command.staticAssert test).render assertionNames) = assertionsTokens := by
  simp only [bodyAssertions, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
def statementTokens : List String := [
  "application_tail", "(", "text", ",", "context", ",", "input", ",", "end_only", ",", "true", ",", "main_catalog", "(",
  "frame", ",", "info", ")", ",", "frame", ".", "procedures", ")"]
set_option linter.unusedSimpArgs false in
private theorem statementEq : tail.render = statementTokens := by
  simp only [tail, Call.render, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
def ownerTokens : List String := [
  "owner_uses", ":", "constant", "names", ".", "operation_set", ":=", "names", ".", "union", "(", "frame", ".", "direct_uses",
  ",", "completed_effects", "(", "result", ".", "scan", ")", ".", "direct_uses", ")", ";"]

private theorem ownerEq : footer.renderOwner = ownerTokens := by decide +kernel

def endingsTokens : List String := [
  "following", ":=", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "result", ".",
  "scan", ".", "position", ",", "end_keyword", ")", ",", "main_name", ")", ",", "semicolon", ")", ";", "if", "following", "=",
  "0", "or", "else", "skip_at", "(", "text", ",", "following", ")", "/=", "text", "'", "last", "+", "1", "or",
  "else", "result", ".", "scan", ".", "output_on_invalid", "or", "else", "not", "paths", ".", "completed", "(", "result", ".", "scan",
  ".", "facts", ".", "path", ")", "or", "else", "(", "frame", ".", "dynamic_first", "=", "0", "and", "then", "names",
  ".", "requires_arguments", "(", "result", ".", "scan", ".", "called_uses", ")", ")", "then", "return", "invalid_analysis", ";", "end", "if",
  ";", "return", "(", "accepted", "=>", "true", ",", "package_info", "=>", "(", "info", "with", "delta", "main_name", "=>", "(",
  "if", "info", ".", "protected_object", "=", "packages", ".", "no_name", "then", "info", ".", "main_name", "else", "declaration", ")", ",",
  "main_acquires_protected", "=>", "result", ".", "acquires_protected", ",", "main_direct_callees", "=>", "packages", ".", "union_callees", "(", "frame", ".", "direct_callees", ",",
  "result", ".", "scan", ".", "reads", ".", "direct_callees", ")", ")", ",", "main_functions", "=>", "frame", ".", "functions", ",",
  "main_procedures", "=>", "frame", ".", "procedures", ",", "uses_arguments", "=>", "frame", ".", "dynamic_first", "/=", "0", ",", "main_direct_uses", "=>",
  "procedures", ".", "unit_uses", "(", "owner_uses", ",", "frame", ".", "procedures", ")", ",", "main_own_direct_uses", "=>", "owner_uses", ",", "main_io_loaded",
  "=>", "context_clauses", ".", "io_with", "or", "context_clauses", ".", "arguments_with", ",", "uses_assignment", "=>", "result", ".", "scan", ".", "assigned",
  ",", "uses_output", "=>", "result", ".", "scan", ".", "output", ")", ";"]
set_option linter.unusedSimpArgs false in
private theorem endingsEq : footer.render = endingsTokens := by decide +kernel

def bodyTokens : List String :=
  decsTokens ++ ["begin"] ++ headTokens ++ ["frame", ":="] ++ readerTokens ++ [";"] ++
  beginningTokens ++ ["declare"] ++ inputsTokens ++ assertionsTokens ++
  ["result", ":", "constant", "application_scan", ":="] ++ statementTokens ++ [";"] ++ ownerTokens ++ ["begin"] ++
  endingsTokens ++ ["end", ";", "end", "package_main_at", ";"]

theorem render_bodyTokens : render = bodyTokens := by
  simp only [render, bodyTokens, decsEq, headEq, readerEq, beginningEq, inputsEq, assertionsEq, statementEq, ownerEq, endingsEq]

end Silver.ScalarFunctions.Initializers.PackageMain.SourceTokens

namespace Silver.ApplicationPackageMain.Native.SourceChecks
open ScalarFunctions.Initializers

def nativeHeader : List String := ["(", "sources", ":", "units", ".", "bundle", ";", "exports", ":", "parser_state", ";", "info", ":", "packages", ".", "metadata", ")", "return", "analysis_result", "with", "global", "=>", "null", ",", "pre", "=>", "units", ".", "valid", "(", "sources", ")", "and", "then", "valid_state", "(", "sources", ".", "pool", "(", "1", "..", "sources", ".", "used", ")", ",", "exports", ")", "and", "then", "packages", ".", "complete_metadata", "(", "sources", ".", "pool", "(", "1", "..", "sources", ".", "used", ")", ",", "info", ")"]

abbrev nativeBody := PackageMain.SourceTokens.bodyTokens

theorem mainHeader_exact : mainHeader = nativeHeader := by decide +kernel

theorem mainBody_exact : PackageMain.render = nativeBody := PackageMain.SourceTokens.render_bodyTokens

end Silver.ApplicationPackageMain.Native.SourceChecks
