module

public import Silver.OutputSpecCertificate
public import Silver.OutputBodyCertificate
public import Silver.ScalarInitializerSingleSource
public import Silver.ScalarInitializerPackageMainSyntax
public import Silver.ScalarInitializerMainDispatch
public import Silver.ApplicationPackageMainExpressions
public import Silver.ApplicationPackageBodiesControl
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! Bind both single-file forms, the packed Main wrapper and the declaration loop
to the unique declarations in the complete Output_Profile sources. -/

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Predicate

theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  forms := by rw [Outer.rendered_tokens]; decide +kernel
  helper := by decide +kernel
  statements := by
    simp only [renderReadStatements, bodyCall, BodyCall.render, Adapter.adapterFunction, Adapter.Expr.render]
    decide +kernel
  scanStep := by rw [Outer.rendered_scan_step]; decide +kernel
  suffix := by rw [Outer.rendered_scan_suffix]; decide +kernel
  form := by rw [Outer.rendered_form_result]; decide +kernel
  member := by rw [Outer.rendered_is_member]; decide +kernel
  arguments := by rw [Outer.rendered_has_arguments]; decide +kernel
  assigned := by rw [Outer.rendered_has_assignment]; decide +kernel
  output := by rw [Outer.rendered_has_output]; decide +kernel
  executable := by decide +kernel


theorem actual_spec_checked : SpecChecked Silver.Source.outputSpecTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Initializers.MainPhysical.Single

namespace Silver.ScalarFunctions.Initializers.PackageMain
open ApplicationPackageMain.Native

private def decsTokens : List String := [
  "text", ":", "constant", "string", ":=", "sources", ".", "pool", "(", "1", "..", "sources", ".", "used",
  ")", ";", "imported", ":", "constant", "string", ":=", "imported_package", "(", "units", ".", "unit_source", "(", "sources",
  ",", "units", ".", "main_body", ")", ")", ";", "pragma", "assert", "(", "static", "=>", "packages", ".",
  "valid_metadata", "(", "text", ",", "info", ")", ")", ";", "pragma", "assert", "(", "static", "=>", "packages",
  ".", "valid_name", "(", "text", ",", "(", "info", ".", "name_first", ",", "info", ".", "name_after", ")",
  ")", ")", ";", "pragma", "assert", "(", "static", "=>", "valid_name_state", "(", "text", ",", "info", ".",
  "name_first", ",", "info", ".", "name_after", ")", ")", ";", "pragma", "assert", "(", "static", "=>", "info",
  ".", "units", "(", "units", ".", "main_body", ")", ".", "first", "<=", "text", "'", "last", "+",
  "1", ")", ";", "context_clauses", ":", "constant", "names", ".", "context_result", ":=", "names", ".", "read_context", "(",
  "text", ",", "sources", ".", "units", "(", "units", ".", "main_body", ")", ".", "first", ",", "info",
  ".", "name_first", ",", "info", ".", "name_after", ")", ";", "frame", ":", "parser_state", ";", "start", ",",
  "following", ":", "literal_position", ";"]
set_option linter.unusedSimpArgs false in
private theorem decsEq : mainDeclarations.flatMap Declaration.render = decsTokens := by
  simp only [mainDeclarations, Declaration.render, mainAssertions, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
private def headTokens : List String := [
  "if", "not", "same_package_spelling", "(", "text", ",", "info", ",", "imported", ")", "or", "else", "context_clauses", ".",
  "after", "=", "0", "then", "return", "invalid_analysis", ";", "end", "if", ";", "start", ":=", "spark_pragma_after", "(",
  "text", ",", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "take_token", "(", "text", ",",
  "context_clauses", ".", "after", ",", "procedure_keyword", ")", ",", "main_name", ")", ",", "is_keyword", ")", ")", ";",
  "if", "start", "=", "0", "then", "return", "invalid_analysis", ";", "end", "if", ";", "frame", ":=", "imported_frame",
  "(", "text", ",", "exports", ",", "info", ",", "start", ")", ";", "if", "context_clauses", ".", "arguments_with",
  "then", "frame", ":=", "argument_at", "(", "text", ",", "frame", ")", ";", "end", "if", ";", "if",
  "frame", ".", "position", "=", "0", "then", "return", "invalid_analysis", ";", "end", "if", ";"]
set_option linter.unusedSimpArgs false in
private theorem headEq : header.render = headTokens := by
  simp only [header, startHeader, optionalArgument, Command.list, List.foldr, Command.render.eq_1, Command.render.eq_2, Command.render.eq_3, Command.render.eq_4, Command.render.eq_5, Command.render.eq_6, Command.renderElse.eq_1, Command.renderElse.eq_2, Command.renderElse.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
private def readerTokens : List String := [
  "read_declarations", "(", "text", ",", "frame", ",", "context_clauses", ".", "arguments_with", ",", "info", ")"]
set_option linter.unusedSimpArgs false in
private theorem readerEq : read.render = readerTokens := by
  simp only [read, Call.render, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
private def beginningTokens : List String := [
  "frame", ".", "position", ":=", "take_token", "(", "text", ",", "frame", ".", "position", ",", "begin_keyword", ")",
  ";", "if", "frame", ".", "position", "=", "0", "then", "return", "invalid_analysis", ";", "end", "if", ";"]
set_option linter.unusedSimpArgs false in
private theorem beginningEq : beginToken.render = beginningTokens := by
  simp only [beginToken, Command.list, List.foldr, Command.render.eq_1, Command.render.eq_2, Command.render.eq_3, Command.render.eq_4, Command.render.eq_5, Command.render.eq_6, Command.renderElse.eq_1, Command.renderElse.eq_2, Command.renderElse.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
private def inputsTokens : List String := [
  "context", ":", "constant", "body_context", ":=", "context_of", "(", "(", "frame", ",", "frame", ".", "assigned_in_functions", ",",
  "false", ")", ")", ";", "input", ":", "constant", "application_scan", ":=", "application_of", "(", "body_of", "(", "(",
  "frame", ",", "frame", ".", "assigned_in_functions", ",", "false", ")", ")", ")", ";"]
set_option linter.unusedSimpArgs false in
private theorem inputsEq : bodyInputs.flatMap Declaration.render = inputsTokens := by
  simp only [bodyInputs, bodyDeclarations, List.take, Declaration.render, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
private def assertionsTokens : List String := [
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
private def statementTokens : List String := [
  "application_tail", "(", "text", ",", "context", ",", "input", ",", "end_only", ",", "true", ",", "main_catalog", "(",
  "frame", ",", "info", ")", ",", "frame", ".", "procedures", ")"]
set_option linter.unusedSimpArgs false in
private theorem statementEq : tail.render = statementTokens := by
  simp only [tail, Call.render, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel
private def endingsTokens : List String := [
  "following", ":=", "take_token", "(", "text", ",", "take_token", "(", "text", ",", "take_token", "(", "text", ",",
  "result", ".", "scan", ".", "position", ",", "end_keyword", ")", ",", "main_name", ")", ",", "semicolon", ")",
  ";", "if", "following", "=", "0", "or", "else", "skip_at", "(", "text", ",", "following", ")", "/=",
  "text", "'", "last", "+", "1", "or", "else", "not", "paths", ".", "completed", "(", "result", ".",
  "scan", ".", "facts", ".", "path", ")", "then", "return", "invalid_analysis", ";", "end", "if", ";", "return",
  "(", "accepted", "=>", "true", ",", "package_info", "=>", "info", ",", "main_functions", "=>", "frame", ".", "functions",
  ",", "main_procedures", "=>", "frame", ".", "procedures", ",", "uses_arguments", "=>", "context_clauses", ".", "arguments_with", ",", "uses_assignment",
  "=>", "result", ".", "scan", ".", "assigned", ",", "uses_output", "=>", "result", ".", "scan", ".", "output",
  ")", ";"]
set_option linter.unusedSimpArgs false in
private theorem endingsEq : footer.render = endingsTokens := by
  simp only [footer, bodyCommands, Command.list, List.foldr, Command.render.eq_1, Command.render.eq_2, Command.render.eq_3, Command.render.eq_4, Command.render.eq_5, Command.render.eq_6, Command.renderElse.eq_1, Command.renderElse.eq_2, Command.renderElse.eq_3, List.flatMap_cons, List.flatMap_nil, List.append_nil, ApplicationPackageBodies.Statements.Command.render.eq_11]
  decide +kernel

theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  header := by decide +kernel
  body := by
    rw [render, decsEq, headEq, readerEq, beginningEq, inputsEq, assertionsEq, statementEq, endingsEq]
    decide +kernel

end Silver.ScalarFunctions.Initializers.PackageMain

namespace Silver.ScalarFunctions.Initializers.MainDispatch

theorem actual_checked : Checked Silver.Source.outputBodyTokens := by
  constructor <;> decide +kernel

end Silver.ScalarFunctions.Initializers.MainDispatch
