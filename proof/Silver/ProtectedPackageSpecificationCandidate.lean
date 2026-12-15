module

public import Silver.ProtectedPackageSpecificationSource
import all Init.Data.Repr
import all Init.Data.Int.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.Native

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Focused rendering check on the original procedure excerpt. The whole
file certificate is checked separately when the profile sources are joined. -/
def packageTokens : List String := [
  "procedure", "package_spec_at", "(", "text", ":", "string", ";", "info", ":", "in", "out", "packages",
  ".", "metadata", ";", "exports", ":", "out", "parser_state", ")", "with", "global", "=>", "null",
  ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text", "'",
  "length", "in", "1", "..", "max_source_length", ",", "post", "=>", "info", ".", "units", "=",
  "info", ".", "units", "'", "old", "and", "then", "valid_state", "(", "text", ",", "exports",
  ")", "is", "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "package_word",
  "(", "text", ",", "1", ",", "\"package\"", ")", ")", ";", "last", ":", "constant",
  "literal_position", ":=", "name_after", "(", "text", ",", "first", ")", ";", "next", ":", "parser_state",
  ";", "object", ":", "package_object_result", ";", "export", ":", "packages", ".", "export_declaration", ";", "end_first",
  ",", "end_last", ",", "following", ":", "literal_position", ";", "before", ":", "literal_position", ";", "begin",
  "exports", ":=", "invalid_state", ";", "if", "not", "package_name_allowed", "(", "text", ",", "(", "first",
  ",", "last", ")", ")", "then", "return", ";", "end", "if", ";", "info", ".",
  "name_first", ":=", "first", ";", "info", ".", "name_after", ":=", "last", ";", "exports", ":=",
  "(", "initial_state", "with", "delta", "position", "=>", "spark_pragma_after", "(", "text", ",", "take_token", "(",
  "text", ",", "last", ",", "is_keyword", ")", ")", ",", "package_first", "=>", "first", ",",
  "package_after", "=>", "last", ")", ";", "if", "exports", ".", "position", "=", "0", "then",
  "return", ";", "end", "if", ";", "loop", "pragma", "loop_invariant", "(", "info", ".", "units",
  "=", "info", "'", "loop_entry", ".", "units", ")", ";", "pragma", "loop_invariant", "(", "valid_state",
  "(", "text", ",", "exports", ")", ")", ";", "pragma", "loop_invariant", "(", "exports", ".",
  "position", ">", "0", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "exports", ".",
  "position", ")", ";", "before", ":=", "exports", ".", "position", ";", "exit", "when", "take_token",
  "(", "text", ",", "exports", ".", "position", ",", "end_keyword", ")", "/=", "0", ";",
  "if", "package_word", "(", "text", ",", "exports", ".", "position", ",", "\"protected\"", ")", "/=",
  "0", "then", "protected_spec_at", "(", "text", ",", "exports", ",", "info", ")", ";", "if",
  "exports", ".", "position", "=", "0", "then", "return", ";", "end", "if", ";", "elsif",
  "take_token", "(", "text", ",", "exports", ".", "position", ",", "function_keyword", ")", "/=", "0",
  "or", "else", "take_token", "(", "text", ",", "exports", ".", "position", ",", "procedure_keyword", ")",
  "/=", "0", "then", "package_signature_at", "(", "text", ",", "exports", ",", "info", ",", "false",
  ",", "next", ")", ";", "if", "next", ".", "position", "=", "0", "or", "else",
  "info", ".", "routine_count", "=", "0", "then", "exports", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "exports", ".", "position", ":=", "next", ".", "position", ";", "exports",
  ".", "hiding", ":=", "hide_name", "(", "text", ",", "exports", ".", "hiding", ",", "info",
  ".", "routines", "(", "info", ".", "routine_count", ")", ".", "spec_name", ".", "first", ",",
  "info", ".", "routines", "(", "info", ".", "routine_count", ")", ".", "spec_name", ".", "after",
  ")", ";", "else", "if", "info", ".", "protected_object", "/=", "packages", ".", "no_name", "or",
  "else", "info", ".", "export_count", "=", "packages", ".", "max_exports", "then", "exports", ":=", "invalid_state",
  ";", "return", ";", "end", "if", ";", "if", "take_token", "(", "text", ",", "exports",
  ".", "position", ",", "subtype_keyword", ")", "/=", "0", "then", "next", ":=", "subtype_declaration_at", "(",
  "text", ",", "exports", ",", "false", ")", ";", "if", "next", ".", "position", "=",
  "0", "then", "exports", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "declare",
  "item", ":", "constant", "subtype_binding", ":=", "next", ".", "subtype_names", ".", "items", "(", "next",
  ".", "subtype_names", ".", "count", ")", ";", "begin", "if", "not", "package_name_fresh", "(", "text",
  ",", "info", ",", "(", "item", ".", "first", ",", "item", ".", "after", ")",
  ")", "then", "exports", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "export",
  ":=", "(", "name", "=>", "(", "item", ".", "first", ",", "item", ".", "after",
  ")", ",", "kind", "=>", "packages", ".", "integer_subtype", ",", "bounds", "=>", "item", ".",
  "bounds", ",", "type_identity", "=>", "info", ".", "export_count", "+", "2", ",", "others", "=>",
  "<", ">", ")", ";", "end", ";", "else", "object", ":=", "package_object_at", "(", "text",
  ",", "exports", ",", "info", ")", ";", "if", "object", ".", "frame", ".", "position",
  "=", "0", "or", "else", "not", "object", ".", "constant_object", "then", "exports", ":=", "invalid_state",
  ";", "return", ";", "end", "if", ";", "next", ":=", "object", ".", "frame", ";",
  "export", ":=", "(", "name", "=>", "object", ".", "name", ",", "kind", "=>", "packages",
  ".", "boolean_constant", ",", "bounds", "=>", "scalars", ".", "full", ",", "type_name", "=>", "object",
  ".", "mark", ".", "name", ",", "type_identity", "=>", "object", ".", "mark", ".", "identity",
  ",", "initializer_first", "=>", "object", ".", "init_first", ",", "initializer_after", "=>", "object", ".", "init_after",
  ",", "boolean_value", "=>", "object", ".", "boolean_value", ")", ";", "if", "object", ".", "mark",
  ".", "kind", "=", "functions", ".", "integer_kind", "then", "export", ".", "kind", ":=", "packages",
  ".", "integer_constant", ";", "export", ".", "bounds", ":=", "object", ".", "initial_bounds", ";", "end",
  "if", ";", "end", "if", ";", "info", ".", "export_count", ":=", "info", ".", "export_count",
  "+", "1", ";", "info", ".", "exports", "(", "info", ".", "export_count", ")", ":=",
  "export", ";", "exports", ":=", "next", ";", "end", "if", ";", "if", "exports", ".",
  "position", "<=", "before", "or", "else", "not", "valid_state", "(", "text", ",", "exports", ")",
  "then", "exports", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "end", "loop",
  ";", "end_first", ":=", "skip_at", "(", "text", ",", "take_token", "(", "text", ",", "exports",
  ".", "position", ",", "end_keyword", ")", ")", ";", "end_last", ":=", "name_after", "(", "text",
  ",", "end_first", ")", ";", "following", ":=", "take_token", "(", "text", ",", "end_last", ",",
  "semicolon", ")", ";", "if", "info", ".", "routine_count", "=", "0", "or", "else", "not",
  "packages", ".", "same_name", "(", "text", ",", "(", "first", ",", "last", ")", ",",
  "(", "end_first", ",", "end_last", ")", ")", "or", "else", "following", "=", "0", "or",
  "else", "skip_at", "(", "text", ",", "following", ")", "/=", "text", "'", "last", "+",
  "1", "then", "exports", ":=", "invalid_state", ";", "else", "exports", ".", "position", ":=", "following",
  ";", "end", "if", ";", "end", "package_spec_at", ";"
]

open ApplicationNative ApplicationPackageDeclarations Control

theorem package_tree : PackageTree := by
  constructor <;> decide +kernel

theorem package_candidate : PackageSource packageTokens := by
  constructor
  · decide +kernel
  · simp only [packageBody, SpecificationNative.body, Control.Body.render, packageIteration,
      protectedBranch, allowedExportBranch, Statement.list, List.foldr, Statement.render,
      Statement.renderElse, Annotation.render, ApplicationPackageProcedure.Primitive.render, TableKind.count,
      SpecificationNative.entry, SpecificationNative.finish, SpecificationNative.signatureBranch,
      SpecificationNative.objectBranch, SpecificationNative.subtypeBranch, SpecificationNative.storeExport,
      SpecificationNative.progressCheck, SpecificationNative.rejected, SpecificationNative.rejectIf]
    dsimp only [Control.constant, Control.localDeclaration, Declaration.render, Declaration.names,
      Expr.render, Updates.render, Place.expression, Field.name, SpecificationNative.functionNames,
      SpecificationNative.text, SpecificationNative.info, SpecificationNative.exports,
      SpecificationNative.nextFrame, SpecificationNative.object, SpecificationNative.exportItem,
      SpecificationNative.first, SpecificationNative.last, SpecificationNative.name,
      SpecificationNative.position, SpecificationNative.nextPosition, SpecificationNative.exportCount,
      SpecificationNative.routineCount, SpecificationNative.lastRoutine, SpecificationNative.before,
      SpecificationNative.endFirst, SpecificationNative.endLast, SpecificationNative.following,
      SpecificationNative.take, SpecificationNative.item, SpecificationNative.itemName,
      SpecificationNative.mark, call2, call3, call4]
    decide +kernel

end Silver.Packages.ProtectedObjects.Specification.Native
