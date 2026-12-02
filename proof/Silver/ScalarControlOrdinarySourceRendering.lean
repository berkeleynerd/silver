module

public import Silver.ScalarControlOrdinarySource
public import Silver.PredicateBodyCandidates
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.Rendering
open Predicate

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-! Closed rendering equalities are checked separately from the complete
compiler-token traversal. The source gate still compares these same canonical
trees against the full authoritative function bodies. -/

def conditionalTokens : List String := [
  "result", ":", "body_scan", "(", "scan", ".", "count", ")", ":=", "body_token", "(", "text", ",",
  "context", ",", "scan", ",", "if_keyword", ")", ";", "condition", ":", "condition_result", "(",
  "scan", ".", "count", ")", ";", "yes", ":", "scalar_flow", "(", "scan", ".", "count", ")", ";",
  "begin", "read_condition_into", "(", "text", ",", "context", ",", "result", ".", "position", ",",
  "result", ".", "facts", ",", "condition", ",", "catalog", "=>", "catalog", ")", ";", "result", ".",
  "reads", ":=", "packages", ".", "union", "(", "result", ".", "reads", ",", "condition", ".", "reads",
  ".", "state_reads", ")", ";", "result", ".", "position", ":=", "condition", ".", "after", ";",
  "result", ".", "facts", ":=", "condition", ".", "when_true", ";", "result", ":=", "body_token", "(",
  "text", ",", "context", ",", "result", ",", "then_keyword", ")", ";", "if", "result", ".", "position",
  "<=", "scan", ".", "position", "then", "return", "invalid_body", "(", "scan", ")", ";", "end", "if",
  ";", "result", ":=", "read_body", "(", "text", ",", "context", ",", "result", ",", "arm_boundary",
  ",", "catalog", ",", "procedure_catalog", ")", ";", "if", "result", ".", "position", "<=", "scan",
  ".", "position", "then", "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "yes",
  ":=", "result", ".", "facts", ";", "pragma", "assert", "(", "static", "=>", "valid_flow", "(",
  "context", ",", "yes", ")", ")", ";", "result", ".", "facts", ":=", "condition", ".", "when_false",
  ";", "result", ":=", "alternative_body", "(", "text", ",", "context", ",", "result", ",", "catalog",
  ",", "procedure_catalog", ")", ";", "pragma", "assert", "(", "static", "=>", "valid_flow", "(",
  "context", ",", "result", ".", "facts", ")", ")", ";", "lemma_joined_flow", "(", "context", ",",
  "result", ".", "facts", ",", "yes", ")", ";", "join_into", "(", "result", ".", "facts", ",", "yes",
  ")", ";", "pragma", "assert", "(", "static", "=>", "valid_flow", "(", "context", ",", "result", ".",
  "facts", ")", ")", ";", "result", ":=", "body_token", "(", "text", ",", "context", ",", "result", ",",
  "end_keyword", ")", ";", "result", ":=", "body_token", "(", "text", ",", "context", ",", "result",
  ",", "if_keyword", ")", ";", "result", ":=", "body_token", "(", "text", ",", "context", ",", "result",
  ",", "semicolon", ")", ";", "if", "result", ".", "position", "<=", "scan", ".", "position", "then",
  "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "return", "result", ";", "end",
  "conditional_body", ";"
]

theorem conditional_render : functionTokens BodyNative.conditionalFunction "conditional_body" = conditionalTokens := by
  unfold conditionalTokens
  simp only [functionTokens, BodyNative.conditionalFunction, BodyNative.guard, BodyNative.finish,
    BodyNative.Command.list, List.foldr_cons, List.foldr_nil]
  simp only [render.eq_def, renderElse.eq_def, BodyNative.Command.render,
    BodyNative.ScanExpr.render, BodyNative.Test.render, BodyNative.FactsExpr.render]
  decide +kernel

def alternativeTokens : List String := [
  "result", ":", "body_scan", "(", "scan", ".", "count", ")", ":=", "scan", ";", "condition", ":",
  "condition_result", "(", "scan", ".", "count", ")", ";", "yes", ":", "scalar_flow", "(", "scan", ".",
  "count", ")", ";", "begin", "if", "scan", ".", "position", "=", "0", "then", "return", "invalid_body",
  "(", "scan", ")", ";", "end", "if", ";", "if", "take_token", "(", "text", ",", "scan", ".",
  "position", ",", "elsif_keyword", ")", "/=", "0", "then", "result", ":=", "body_token", "(", "text",
  ",", "context", ",", "result", ",", "elsif_keyword", ")", ";", "read_condition_into", "(", "text",
  ",", "context", ",", "result", ".", "position", ",", "result", ".", "facts", ",", "condition", ",",
  "catalog", "=>", "catalog", ")", ";", "result", ".", "reads", ":=", "packages", ".", "union", "(",
  "result", ".", "reads", ",", "condition", ".", "reads", ".", "state_reads", ")", ";", "result", ".",
  "position", ":=", "condition", ".", "after", ";", "result", ".", "facts", ":=", "condition", ".",
  "when_true", ";", "result", ":=", "body_token", "(", "text", ",", "context", ",", "result", ",",
  "then_keyword", ")", ";", "if", "result", ".", "position", "<=", "scan", ".", "position", "then",
  "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "result", ":=", "read_body", "(",
  "text", ",", "context", ",", "result", ",", "arm_boundary", ",", "catalog", ",", "procedure_catalog",
  ")", ";", "if", "result", ".", "position", "<=", "scan", ".", "position", "then", "return",
  "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "yes", ":=", "result", ".", "facts", ";",
  "pragma", "assert", "(", "static", "=>", "valid_flow", "(", "context", ",", "yes", ")", ")", ";",
  "result", ".", "facts", ":=", "condition", ".", "when_false", ";", "result", ":=", "alternative_body",
  "(", "text", ",", "context", ",", "result", ",", "catalog", ",", "procedure_catalog", ")", ";",
  "pragma", "assert", "(", "static", "=>", "valid_flow", "(", "context", ",", "result", ".", "facts",
  ")", ")", ";", "lemma_joined_flow", "(", "context", ",", "result", ".", "facts", ",", "yes", ")", ";",
  "join_into", "(", "result", ".", "facts", ",", "yes", ")", ";", "pragma", "assert", "(", "static",
  "=>", "valid_flow", "(", "context", ",", "result", ".", "facts", ")", ")", ";", "return", "result",
  ";", "elsif", "take_token", "(", "text", ",", "scan", ".", "position", ",", "else_keyword", ")", "/=",
  "0", "then", "result", ":=", "body_token", "(", "text", ",", "context", ",", "result", ",",
  "else_keyword", ")", ";", "if", "result", ".", "position", "<=", "scan", ".", "position", "then",
  "return", "invalid_body", "(", "scan", ")", ";", "end", "if", ";", "return", "read_body", "(", "text",
  ",", "context", ",", "result", ",", "end_only", ",", "catalog", ",", "procedure_catalog", ")", ";",
  "elsif", "take_token", "(", "text", ",", "scan", ".", "position", ",", "end_keyword", ")", "/=", "0",
  "then", "return", "scan", ";", "else", "return", "invalid_body", "(", "scan", ")", ";", "end", "if",
  ";", "end", "alternative_body", ";"
]

theorem alternative_render : functionTokens BodyNative.alternativeFunction "alternative_body" = alternativeTokens := by
  unfold alternativeTokens
  simp only [functionTokens, BodyNative.alternativeFunction, BodyNative.guard,
    BodyNative.Command.list, List.foldr_cons, List.foldr_nil]
  simp only [render.eq_def, renderElse.eq_def, BodyNative.Command.render,
    BodyNative.ScanExpr.render, BodyNative.Test.render, BodyNative.FactsExpr.render]
  decide +kernel

def readTokens : List String := BodyNative.candidate_read_body

theorem read_render : functionTokens BodyNative.readFunction "read_body" = readTokens := by
  unfold readTokens BodyNative.candidate_read_body
  simp only [functionTokens, BodyNative.readFunction, BodyNative.guard,
    BodyNative.Command.list, List.foldr_cons, List.foldr_nil]
  simp only [render.eq_def, renderElse.eq_def, BodyNative.Command.render,
    BodyNative.ScanExpr.render, BodyNative.Test.render]
  decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary.Rendering
