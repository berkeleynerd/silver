module

public import Silver.ProtectedDeclarationSource
import all Init.Data.Repr
import all Init.Data.Int.Repr

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.DeclarationNative

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

def declarationTokens : List String := [
  "function", "component_literal", "(", "text", ":", "string", ";", "hiding", ":", "hidden_marks", ";", "object",
  ":", "package_object_result", ")", "return", "boolean", "with", "global", "=>", "null", ",", "pre", "=>",
  "text", "'", "first", "=", "1", "and", "then", "text", "'", "length", "in", "1",
  "..", "max_source_length", "and", "then", "object", ".", "init_first", "<=", "text", "'", "last", "+",
  "1", "is", "first", ":", "literal_position", ":=", "object", ".", "init_first", ";", "begin", "if",
  "first", "=", "0", "or", "else", "first", ">", "text", "'", "last", "or", "else",
  "object", ".", "init_after", "<=", "first", "then", "return", "false", ";", "elsif", "object", ".",
  "mark", ".", "kind", "=", "functions", ".", "boolean_kind", "then", "return", "(", "not", "hiding",
  ".", "true_hidden", "and", "then", "take_token", "(", "text", ",", "first", ",", "true_name", ")",
  "=", "object", ".", "init_after", ")", "or", "else", "(", "not", "hiding", ".", "false_hidden",
  "and", "then", "take_token", "(", "text", ",", "first", ",", "false_name", ")", "=", "object",
  ".", "init_after", ")", ";", "end", "if", ";", "if", "text", "(", "first", ")",
  "in", "'+'", "|", "'-'", "then", "first", ":=", "skip_at", "(", "text", ",", "first",
  "+", "1", ")", ";", "end", "if", ";", "return", "silver_scalar_literals", ".", "read_integer", "(",
  "text", ",", "first", ")", ".", "after", "=", "object", ".", "init_after", ";", "end",
  "component_literal", ";",
  "procedure", "protected_spec_at", "(", "text", ":", "string", ";", "outer", ":", "in", "out", "parser_state",
  ";", "info", ":", "in", "out", "packages", ".", "metadata", ")", "with", "global", "=>",
  "null", ",", "pre", "=>", "text", "'", "first", "=", "1", "and", "then", "text",
  "'", "length", "in", "1", "..", "max_source_length", "and", "then", "valid_state", "(", "text", ",",
  "outer", ")", ",", "post", "=>", "info", ".", "units", "=", "info", ".", "units",
  "'", "old", "and", "then", "valid_state", "(", "text", ",", "outer", ")", "and", "then",
  "(", "outer", ".", "position", "=", "0", "or", "else", "(", "outer", ".", "position",
  ">", "outer", ".", "position", "'", "old", "and", "then", "info", ".", "protected_object", "/=",
  "packages", ".", "no_name", "and", "then", "info", ".", "protected_state_count", "=", "info", ".", "state_count",
  "and", "then", "info", ".", "state_count", ">", "0", "and", "then", "info", ".", "protected_routine_count",
  "=", "info", ".", "routine_count", "and", "then", "info", ".", "routine_count", ">", "0", ")",
  ")", "is", "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "package_word",
  "(", "text", ",", "outer", ".", "position", ",", "\"protected\"", ")", ")", ";", "last",
  ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "first", ")", ";", "name",
  ":", "constant", "packages", ".", "name_span", ":=", "(", "first", ",", "last", ")", ";",
  "inner", ",", "next", ":", "parser_state", ";", "object", ":", "package_object_result", ";", "before", ",",
  "end_first", ",", "end_after", ":", "literal_position", ";", "begin", "if", "info", ".", "protected_object", "/=",
  "packages", ".", "no_name", "or", "else", "info", ".", "state_count", "/=", "0", "or", "else",
  "info", ".", "routine_count", "/=", "0", "or", "else", "not", "package_name_fresh", "(", "text", ",",
  "info", ",", "name", ")", "then", "outer", ":=", "invalid_state", ";", "return", ";", "end",
  "if", ";", "info", ".", "protected_object", ":=", "name", ";", "outer", ".", "hiding", ":=",
  "hide_name", "(", "text", ",", "outer", ".", "hiding", ",", "first", ",", "last", ")",
  ";", "inner", ":=", "(", "outer", "with", "delta", "position", "=>", "take_token", "(", "text",
  ",", "last", ",", "is_keyword", ")", ")", ";", "while", "inner", ".", "position", "/=",
  "0", "and", "then", "package_word", "(", "text", ",", "inner", ".", "position", ",", "\"private\"",
  ")", "=", "0", "loop", "pragma", "loop_invariant", "(", "valid_state", "(", "text", ",", "inner",
  ")", "and", "then", "inner", ".", "position", ">", "outer", ".", "position", ")", ";",
  "pragma", "loop_invariant", "(", "info", ".", "units", "=", "info", "'", "loop_entry", ".", "units",
  ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "inner", ".", "position", ")", ";",
  "before", ":=", "inner", ".", "position", ";", "package_signature_at", "(", "text", ",", "inner", ",",
  "info", ",", "false", ",", "next", ",", "protected_member", "=>", "true", ")", ";", "if",
  "next", ".", "position", "<=", "before", "or", "else", "info", ".", "routine_count", "=", "0",
  "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "info", ".",
  "protected_routine_count", ":=", "info", ".", "routine_count", ";", "declare", "item", ":", "constant", "packages", ".",
  "name_span", ":=", "info", ".", "routines", "(", "info", ".", "routine_count", ")", ".", "spec_name",
  ";", "begin", "if", "not", "packages", ".", "valid_name", "(", "text", ",", "item", ")",
  "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "inner", ":=",
  "hide_outer", "(", "text", ",", "inner", ",", "info", ",", "item", ")", ";", "if",
  "inner", ".", "position", "=", "0", "then", "outer", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "end", ";", "inner", ".", "position", ":=", "next", ".", "position",
  ";", "end", "loop", ";", "inner", ".", "position", ":=", "package_word", "(", "text", ",",
  "inner", ".", "position", ",", "\"private\"", ")", ";", "if", "info", ".", "routine_count", "=",
  "0", "or", "else", "inner", ".", "position", "=", "0", "then", "outer", ":=", "invalid_state",
  ";", "return", ";", "end", "if", ";", "while", "take_token", "(", "text", ",", "inner",
  ".", "position", ",", "end_keyword", ")", "=", "0", "loop", "pragma", "loop_invariant", "(", "valid_state",
  "(", "text", ",", "inner", ")", "and", "then", "inner", ".", "position", ">", "outer",
  ".", "position", ")", ";", "pragma", "loop_invariant", "(", "info", ".", "units", "=", "info",
  "'", "loop_entry", ".", "units", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "inner",
  ".", "position", ")", ";", "if", "info", ".", "state_count", "=", "packages", ".", "max_states",
  "then", "outer", ":=", "invalid_state", ";", "return", ";", "end", "if", ";", "before", ":=",
  "inner", ".", "position", ";", "object", ":=", "package_object_at", "(", "text", ",", "inner", ",",
  "info", ",", "protected_component", "=>", "true", ")", ";", "if", "object", ".", "frame", ".",
  "position", "<=", "before", "or", "else", "object", ".", "constant_object", "or", "else", "not", "component_literal",
  "(", "text", ",", "hidden_outer", "(", "text", ",", "inner", ")", ",", "object", ")",
  "then", "outer", ":=", "invalid_state", ";", "return", ";",
  "end", "if", ";", "info", ".", "state_count", ":=", "info", ".", "state_count", "+", "1",
  ";", "info", ".", "protected_state_count", ":=", "info", ".", "state_count", ";", "info", ".", "states",
  "(", "info", ".", "state_count", ")", ":=", "state_declaration", "(", "object", ")", ";", "inner",
  ":=", "object", ".", "frame", ";", "end", "loop", ";", "end_first", ":=", "skip_at", "(",
  "text", ",", "take_token", "(", "text", ",", "inner", ".", "position", ",", "end_keyword", ")",
  ")", ";", "end_after", ":=", "name_after", "(", "text", ",", "end_first", ")", ";", "info",
  ".", "protected_spec_end", ":=", "(", "end_first", ",", "end_after", ")", ";", "before", ":=", "take_token",
  "(", "text", ",", "end_after", ",", "semicolon", ")", ";", "if", "info", ".", "protected_object",
  "/=", "name", "or", "else", "not", "packages", ".", "same_name", "(", "text", ",", "name",
  ",", "info", ".", "protected_spec_end", ")", "or", "else", "before", "<=", "outer", ".", "position",
  "or", "else", "info", ".", "protected_state_count", "=", "0", "or", "else", "info", ".", "protected_state_count",
  "/=", "info", ".", "state_count", "or", "else", "info", ".", "protected_routine_count", "=", "0", "or",
  "else", "info", ".", "protected_routine_count", "/=", "info", ".", "routine_count", "then", "outer", ":=", "invalid_state",
  ";", "else", "outer", ".", "position", ":=", "before", ";", "end", "if", ";", "end",
  "protected_spec_at", ";"
]

open ApplicationNative ApplicationPackageDeclarations Control

theorem candidate_checked : Checked declarationTokens := by
  constructor
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · simp only [procedure, Procedure.render, declarations, enter, membersGuard, member, privatePart,
      componentsGuard, component, finish, annotations, rejected, rejectIf, Statement.list, List.foldr,
      Statement.render, Statement.renderElse, Annotation.render, ApplicationPackageProcedure.Primitive.render,
      TableKind.count]
    dsimp only [Control.constant, Control.localDeclaration, Declaration.render, Declaration.names, Expr.render,
      Updates.render, Place.expression, Field.name, names, Control.call2, Control.call3, Control.call4,
      text, outer, inner, nextFrame, object, info, before, endFirst, endAfter, first, last, name, item, pos,
      count, routineCount, protectedName, closingName, take, word]
    decide +kernel

end Silver.Packages.ProtectedObjects.Specification.DeclarationNative
