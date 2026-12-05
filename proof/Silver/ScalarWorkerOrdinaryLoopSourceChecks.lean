module

public import Silver.ScalarWorkerOrdinaryLoopSource
public import Silver.OutputBodyCertificate
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.LoopSource

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

-- Flattening the concrete rendering keeps the two kernel reductions independent.
private def bodyTokens : List String := [
  "result", ":", "body_scan", "(", "scan", ".", "count", ")", ":=", "body_token", "(", "text", ",", "context",
  ",", "scan", ",", "for_keyword", ")", ";", "first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text",
  ",", "result", ".", "position", ")", ";", "after", ":", "constant", "literal_position", ":=", "name_after", "(", "text",
  ",", "first", ")", ";", "low", ",", "high", ":", "scalar_expressions", ".", "expression_result", ";", "index_bounds", ":",
  "scalars", ".", "interval", ";", "definite", ":", "boolean", ";", "begin", "if", "first", "=", "0", "or",
  "else", "after", "<=", "first", "or", "else", "(", "forbidden_name", "(", "text", ",", "first", ",", "after",
  ")", "and", "then", "not", "name_is", "(", "text", ",", "first", ",", "after", ",", "\"string\"", ")",
  ")", "or", "else", "(", "context", ".", "dynamic_first", "/=", "0", "and", "then", "name_is", "(", "text",
  ",", "first", ",", "after", ",", "\"silver_arguments\"", ")", ")", "or", "else", "(", "context", ".", "package_first",
  "/=", "0", "and", "then", "equal_name", "(", "text", ",", "context", ".", "package_first", ",", "context", ".",
  "package_after", ",", "first", ",", "after", ")", ")", "or", "else", "context", ".", "scalar_names", ".", "count",
  "=", "scalar_expressions", ".", "max_bindings", "then", "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";",
  "if", "take_token", "(", "text", ",", "after", ",", "of_keyword", ")", "/=", "0", "then", "if", "context",
  ".", "pure", "then", "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "result", ".",
  "position", ":=", "take_token", "(", "text", ",", "after", ",", "of_keyword", ")", ";", "if", "take_token", "(",
  "text", ",", "result", ".", "position", ",", "reverse_keyword", ")", "/=", "0", "then", "result", ".", "position",
  ":=", "take_token", "(", "text", ",", "result", ".", "position", ",", "reverse_keyword", ")", ";", "end", "if",
  ";", "declare", "array_first", ":", "constant", "literal_position", ":=", "skip_at", "(", "text", ",", "result", ".", "position",
  ")", ";", "array_after", ":", "constant", "literal_position", ":=", "name_after", "(", "text", ",", "array_first", ")", ";",
  "target", ":", "constant", "array_bindings", ".", "binding_count", ":=", "array_target", "(", "text", ",", "context", ",", "result",
  ".", "position", ")", ";", "begin", "if", "array_first", "=", "0", "or", "else", "array_after", "<=", "array_first",
  "or", "else", "equal_name", "(", "text", ",", "first", ",", "after", ",", "array_first", ",", "array_after", ")",
  "or", "else", "target", "=", "0", "or", "else", "context", ".", "array_names", ".", "items", "(", "target",
  ")", ".", "mutable", "or", "else", "context", ".", "array_names", ".", "items", "(", "target", ")", ".",
  "boolean_elements", "then", "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "result", ".", "position",
  ":=", "take_token", "(", "text", ",", "array_after", ",", "loop_keyword", ")", ";", "index_bounds", ":=", "context", ".",
  "array_names", ".", "items", "(", "target", ")", ".", "component_bounds", ";", "end", ";", "definite", ":=", "true",
  ";", "else", "result", ".", "position", ":=", "take_token", "(", "text", ",", "after", ",", "in_keyword", ")",
  ";", "if", "take_token", "(", "text", ",", "result", ".", "position", ",", "reverse_keyword", ")", "/=", "0",
  "then", "result", ".", "position", ":=", "take_token", "(", "text", ",", "result", ".", "position", ",", "reverse_keyword",
  ")", ";", "end", "if", ";", "declare", "shape", ":", "constant", "scalar_expressions", ".", "expression_result", ":=", "scalar_expressions",
  ".", "read_array_attribute", "(", "text", ",", "result", ".", "position", ",", "context", ".", "scalar_names", ",", "context",
  ".", "array_names", ",", "first", ",", "after", ",", "range_query", "=>", "true", ")", ";", "begin", "if",
  "shape", ".", "after", "/=", "0", "then", "result", ".", "position", ":=", "take_token", "(", "text", ",",
  "shape", ".", "after", ",", "loop_keyword", ")", ";", "index_bounds", ":=", "shape", ".", "bounds", ";", "definite",
  ":=", "true", ";", "else", "low", ":=", "read_counted_bound", "(", "text", ",", "context", ",", "result", ".",
  "position", ",", "scan", ".", "facts", ",", "first", ",", "after", ",", "catalog", "=>", "catalog", ")",
  ";", "result", ".", "position", ":=", "take_token", "(", "text", ",", "low", ".", "after", ",", "range_delimiter",
  ")", ";", "high", ":=", "read_counted_bound", "(", "text", ",", "context", ",", "result", ".", "position", ",",
  "scan", ".", "facts", ",", "first", ",", "after", ",", "catalog", "=>", "catalog", ")", ";", "result",
  ".", "reads", ":=", "scalar_expressions", ".", "union_reads", "(", "result", ".", "reads", ",", "scalar_expressions", ".", "union_reads",
  "(", "low", ".", "reads", ",", "high", ".", "reads", ")", ")", ";", "result", ".", "position",
  ":=", "take_token", "(", "text", ",", "high", ".", "after", ",", "loop_keyword", ")", ";", "index_bounds", ":=",
  "(", "if", "scalars", ".", "is_empty", "(", "low", ".", "bounds", ")", "or", "else", "scalars", ".",
  "is_empty", "(", "high", ".", "bounds", ")", "then", "scalars", ".", "empty", "else", "scalars", ".", "normalize",
  "(", "(", "low", ".", "bounds", ".", "lower", ",", "high", ".", "bounds", ".", "upper", ")",
  ")", ")", ";", "definite", ":=", "not", "scalars", ".", "is_empty", "(", "low", ".", "bounds", ")",
  "and", "then", "not", "scalars", ".", "is_empty", "(", "high", ".", "bounds", ")", "and", "then", "low",
  ".", "bounds", ".", "upper", "<=", "high", ".", "bounds", ".", "lower", ";", "end", "if", ";",
  "end", ";", "end", "if", ";", "if", "result", ".", "position", "<=", "scan", ".", "position", "then",
  "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "widen_into", "(", "context", ",", "result",
  ".", "facts", ")", ";", "pragma", "assert", "(", "static", "=>", "valid_flow", "(", "context", ",", "result",
  ".", "facts", ")", ")", ";", "declare", "inner", ":", "body_context", ":=", "context", ";", "inner_scan", ":",
  "body_scan", "(", "scan", ".", "count", "+", "1", ")", ";", "begin", "inner", ".", "scalar_names", ".",
  "count", ":=", "context", ".", "scalar_names", ".", "count", "+", "1", ";", "inner", ".", "scalar_names", ".",
  "items", "(", "inner", ".", "scalar_names", ".", "count", ")", ":=", "(", "first", ",", "after", ",",
  "index_bounds", ",", "false", ",", "index_bounds", ",", "false", ",", "0", ",", "0", ")", ";", "inner_scan",
  ".", "position", ":=", "result", ".", "position", ";", "inner_scan", ".", "target", ":=", "result", ".", "target",
  ";", "inner_scan", ".", "capacity", ":=", "result", ".", "capacity", ";", "inner_scan", ".", "assigned", ":=", "result",
  ".", "assigned", ";", "inner_scan", ".", "output", ":=", "result", ".", "output", ";", "inner_scan", ".", "reads",
  ":=", "result", ".", "reads", ";", "inner_scan", ".", "writes", ":=", "result", ".", "writes", ";", "inner_scan",
  ".", "direct_uses", ":=", "result", ".", "direct_uses", ";", "inner_scan", ".", "called_uses", ":=", "result", ".", "called_uses",
  ";", "inner_scan", ".", "output_on_invalid", ":=", "result", ".", "output_on_invalid", ";", "inner_scan", ".", "facts", ".", "path",
  ":=", "(", "if", "scalars", ".", "is_empty", "(", "index_bounds", ")", "then", "paths", ".", "empty_context", "else",
  "result", ".", "facts", ".", "path", ")", ";", "inner_scan", ".", "facts", ".", "values", ":=", "(",
  "others", "=>", "scalars", ".", "empty", ")", ";", "for", "index", "in", "result", ".", "facts", ".",
  "values", "'", "range", "loop", "pragma", "loop_invariant", "(", "static", "=>", "(", "for", "all", "done", "in",
  "result", ".", "facts", ".", "values", "'", "first", "..", "index", "-", "1", "=>", "inner_scan", ".",
  "facts", ".", "values", "(", "done", ")", "=", "result", ".", "facts", ".", "values", "(", "done",
  ")", ")", ")", ";", "inner_scan", ".", "facts", ".", "values", "(", "index", ")", ":=", "result",
  ".", "facts", ".", "values", "(", "index", ")", ";", "end", "loop", ";", "pragma", "assert", "(",
  "static", "=>", "(", "for", "all", "index", "in", "result", ".", "facts", ".", "values", "'", "range",
  "=>", "inner_scan", ".", "facts", ".", "values", "(", "index", ")", "=", "result", ".", "facts", ".",
  "values", "(", "index", ")", ")", ")", ";", "pragma", "assert", "(", "static", "=>", "(", "for",
  "all", "index", "in", "1", "..", "context", ".", "scalar_names", ".", "count", "=>", "inner", ".", "scalar_names",
  ".", "items", "(", "index", ")", "=", "context", ".", "scalar_names", ".", "items", "(", "index", ")",
  ")", ")", ";", "pragma", "assert", "(", "static", "=>", "inner", ".", "declaration_count", "=", "context", ".",
  "declaration_count", ")", ";", "inner_scan", ".", "facts", ".", "values", "(", "inner_scan", ".", "count", ")", ":=",
  "index_bounds", ";", "pragma", "assert", "(", "static", "=>", "not", "inner", ".", "scalar_names", ".", "items", "(",
  "inner_scan", ".", "count", ")", ".", "mutable", ")", ";", "pragma", "assert", "(", "static", "=>", "inner_scan",
  ".", "count", ">", "inner", ".", "declaration_count", ")", ";", "pragma", "assert", "(", "static", "=>", "included",
  "(", "inner_scan", ".", "facts", ".", "values", "(", "inner_scan", ".", "count", ")", ",", "inner", ".",
  "scalar_names", ".", "items", "(", "inner_scan", ".", "count", ")", ".", "bounds", ")", ")", ";", "pragma",
  "assert", "(", "static", "=>", "valid_flow", "(", "inner", ",", "inner_scan", ".", "facts", ")", ")", ";",
  "inner_scan", ":=", "read_body", "(", "text", ",", "inner", ",", "inner_scan", ",", "end_only", ",", "catalog", ",",
  "procedure_catalog", ")", ";", "if", "inner_scan", ".", "position", "<=", "scan", ".", "position", "then", "return", "invalid_body",
  "(", "scan", ")", ";", "end", "if", ";", "result", ".", "position", ":=", "inner_scan", ".", "position",
  ";", "result", ".", "target", ":=", "inner_scan", ".", "target", ";", "result", ".", "capacity", ":=", "inner_scan",
  ".", "capacity", ";", "result", ".", "assigned", ":=", "inner_scan", ".", "assigned", ";", "result", ".", "output",
  ":=", "inner_scan", ".", "output", ";", "result", ".", "reads", ":=", "inner_scan", ".", "reads", ";", "result",
  ".", "writes", ":=", "inner_scan", ".", "writes", ";", "result", ".", "direct_uses", ":=", "inner_scan", ".", "direct_uses",
  ";", "result", ".", "called_uses", ":=", "inner_scan", ".", "called_uses", ";", "result", ".", "output_on_invalid", ":=", "inner_scan",
  ".", "output_on_invalid", ";", "if", "scalars", ".", "is_empty", "(", "index_bounds", ")", "then", "result", ".", "facts",
  ":=", "scan", ".", "facts", ";", "elsif", "definite", "then", "result", ".", "facts", ".", "path", ":=",
  "inner_scan", ".", "facts", ".", "path", ";", "else", "result", ".", "facts", ".", "path", ":=", "paths",
  ".", "join", "(", "scan", ".", "facts", ".", "path", ",", "inner_scan", ".", "facts", ".", "path",
  ")", ";", "end", "if", ";", "end", ";", "result", ":=", "body_token", "(", "text", ",", "context",
  ",", "result", ",", "end_keyword", ")", ";", "result", ":=", "body_token", "(", "text", ",", "context", ",",
  "result", ",", "loop_keyword", ")", ";", "result", ":=", "body_token", "(", "text", ",", "context", ",", "result",
  ",", "semicolon", ")", ";", "if", "result", ".", "position", "<=", "scan", ".", "position", "then", "return",
  "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "return", "result", ";", "end", "loop_body", ";"
]

open Predicate Compose Loop.Program
private theorem rendered : render Loop.Program.body = bodyTokens := by
  simp only [render, Loop.Program.body, Loop.Program.header, renderHeader, renderCopies, MaskField.name, ReadMask.render,
    arrayPath, rangeOpened, boundCall, declarations, fields, releasePath, updates,
    LoopNative.Command.render, LoopNative.Command.renderElse, LoopNative.Command.list,
    LoopNative.Test.render, LoopNative.Update.render, LoopNative.guard, LoopNative.ScanField.name,
    List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  decide +kernel

theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  body := by
    rw [rendered]
    decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.LoopSource
