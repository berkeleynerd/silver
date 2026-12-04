module

public import Silver.ScalarExpressionFunctionPackageCompletionCandidate
public import Silver.ScalarInitializerPackageGlobalSourceChecks
import all Init.Data.Repr

@[expose] public section

namespace Silver.ApplicationPackageBodies.SourceChecks.Current
open SourceBridge
open ScalarFunctions.ExpressionFunctions ScalarFunctions.Initializers

/-- The current completion selects expression or ordinary execution on the
original text. The enclosing unit loops call that completion and the current
object reader with their exact native arguments. -/
structure Checked (tokens : List String) : Prop where
  completion : PackageNative.Checked tokens
  unitTree : ApplicationPackageUnit.Native.CheckedTree
  unitHeader : procedureHeader "package_body_at" "is" tokens = some SourceChecks.unitHeader
  unitBody : ordinaryProcedure "package_body_at" tokens =
    some (ApplicationPackageUnit.Native.body.render ApplicationPackageUnit.Native.functionNames)
  object : PackageObjectNative.Checked tokens

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/- The complete Package_Body_At procedure, Ada fragment SHA256 041d630f091f27df745878de82d1d406657be689f04a863ae37afbcee5148a30. -/
private def unitTokens : List String := [
  "procedure", "package_body_at", "(", "text", ":", "string", ";", "exports", ":", "parser_state", ";", "info", ":", "in",
  "out", "packages", ".", "metadata", ";", "accepted", ":", "out", "boolean", ")", "with", "global", "=>", "null",
  ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in",
  "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",", "exports", ")", "and", "then", "info",
  ".", "units", "(", "units", ".", "package_body", ")", ".", "first", "<=", "text", "'", "last", "+",
  "1", "is", "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "package_word", "(", "text",
  ",", "package_word", "(", "text", ",", "info", ".", "units", "(", "units", ".", "package_body", ")", ".",
  "first", ",", "\"package\"", ")", ",", "\"body\"", ")", ")", ";", "last", ":", "constant", "literal_position", ":=",
  "name_after", "(", "text", ",", "first", ")", ";", "globals", ":", "parser_state", ":=", "exports", ";", "object",
  ":", "package_object_result", ";", "end_first", ",", "end_last", ",", "following", ",", "before", ":", "literal_position", ";", "begin",
  "accepted", ":=", "false", ";", "if", "not", "packages", ".", "same_name", "(", "text", ",", "(", "first",
  ",", "last", ")", ",", "(", "info", ".", "name_first", ",", "info", ".", "name_after", ")", ")",
  "then", "return", ";", "end", "if", ";", "info", ".", "body_name_first", ":=", "first", ";", "info", ".",
  "body_name_after", ":=", "last", ";", "globals", ".", "position", ":=", "spark_pragma_after", "(", "text", ",", "take_token", "(",
  "text", ",", "last", ",", "is_keyword", ")", ")", ";", "if", "globals", ".", "position", "=", "0",
  "then", "return", ";", "end", "if", ";", "while", "take_token", "(", "text", ",", "globals", ".", "position",
  ",", "function_keyword", ")", "=", "0", "and", "then", "take_token", "(", "text", ",", "globals", ".", "position",
  ",", "procedure_keyword", ")", "=", "0", "and", "then", "take_token", "(", "text", ",", "globals", ".", "position",
  ",", "end_keyword", ")", "=", "0", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "globals",
  ")", "and", "then", "globals", ".", "position", ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases",
  "=>", "globals", ".", "position", ")", ";", "if", "info", ".", "state_count", "=", "packages", ".", "max_states",
  "then", "return", ";", "end", "if", ";", "before", ":=", "globals", ".", "position", ";", "object", ":=",
  "package_object_at", "(", "text", ",", "globals", ",", "info", ")", ";", "if", "object", ".", "frame", ".",
  "position", "<=", "before", "or", "else", "object", ".", "constant_object", "then", "return", ";", "end", "if", ";",
  "info", ".", "state_count", ":=", "info", ".", "state_count", "+", "1", ";", "info", ".", "states", "(",
  "info", ".", "state_count", ")", ":=", "(", "name", "=>", "object", ".", "name", ",", "kind", "=>",
  "object", ".", "mark", ".", "kind", ",", "type_name", "=>", "object", ".", "mark", ".", "name", ",",
  "type_identity", "=>", "object", ".", "mark", ".", "identity", ",", "declared_bounds", "=>", "object", ".", "mark", ".",
  "bounds", ",", "initial_bounds", "=>", "object", ".", "initial_bounds", ",", "initializer_first", "=>", "object", ".", "init_first", ",",
  "initializer_after", "=>", "object", ".", "init_after", ",", "boolean_initial", "=>", "object", ".", "boolean_value", ")", ";", "globals",
  ":=", "object", ".", "frame", ";", "end", "loop", ";", "while", "info", ".", "completed", "<", "info",
  ".", "routine_count", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "globals", ")", "and", "then",
  "globals", ".", "position", ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "info", ".",
  "completed", ")", ";", "before", ":=", "globals", ".", "position", ";", "package_completion_at", "(", "text", ",", "globals",
  ",", "info", ")", ";", "if", "globals", ".", "position", "<=", "before", "then", "return", ";", "end",
  "if", ";", "end", "loop", ";", "end_first", ":=", "skip_at", "(", "text", ",", "take_token", "(", "text",
  ",", "globals", ".", "position", ",", "end_keyword", ")", ")", ";", "end_last", ":=", "name_after", "(", "text",
  ",", "end_first", ")", ";", "following", ":=", "take_token", "(", "text", ",", "end_last", ",", "semicolon", ")",
  ";", "accepted", ":=", "packages", ".", "same_name", "(", "text", ",", "(", "end_first", ",", "end_last", ")",
  ",", "(", "info", ".", "name_first", ",", "info", ".", "name_after", ")", ")", "and", "then", "following",
  "/=", "0", "and", "then", "skip_at", "(", "text", ",", "following", ")", "=", "text", "'", "last",
  "+", "1", ";", "end", "package_body_at", ";"
]

private theorem unitBody_exact : ordinaryProcedure "package_body_at" unitTokens =
    some (ApplicationPackageUnit.Native.body.render ApplicationPackageUnit.Native.functionNames) := by
  simp only [ApplicationPackageUnit.Native.body, ApplicationPackageProcedure.Body.render,
    ApplicationPackageUnit.Native.commands, ApplicationPackageUnit.Native.prefixCommands,
    ApplicationPackageUnit.Native.footerCommands, ApplicationPackageUnit.Native.objectLoopBody,
    ApplicationPackageUnit.Native.routineLoopBody, ApplicationPackageProcedure.Command.list,
    List.foldr, ApplicationPackageProcedure.Command.render, ApplicationPackageProcedure.Command.renderElse]
  decide +kernel

theorem actual_checked : Checked Source.outputBodyTokens where
  completion := {
    header := by
      refine Eq.trans ?_ PackageNative.Candidate.checked.header
      decide +kernel
    body := by
      refine Eq.trans ?_ PackageNative.Candidate.checked.body
      decide +kernel }
  unitTree := ApplicationPackageUnit.Native.checked_tree
  unitHeader := by decide +kernel
  unitBody := by
    refine Eq.trans ?_ unitBody_exact
    decide +kernel
  object := ApplicationPackageDeclarations.ObjectSourceChecks.actual_checked.object

end Silver.ApplicationPackageBodies.SourceChecks.Current
