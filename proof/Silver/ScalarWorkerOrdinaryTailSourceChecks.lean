module

public import Silver.ScalarWorkerOrdinaryTailSource
public import Silver.OutputBodyCertificate
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.OrdinaryTailSource

private def bodyTokens : List String := [
  "result", ":", "body_scan", "(", "scan", ".", "count", ")", ":=", "scan", ";", "before", ":", "literal_position", ";", "begin", "while", "result",
  ".", "position", "/=", "0", "and", "then", "not", "at_body_stop", "(", "text", ",", "result", ".", "position", ",", "stop", ")", "loop",
  "pragma", "loop_invariant", "(", "valid_body", "(", "text", ",", "context", ",", "result", ")", ")", ";", "pragma", "loop_invariant", "(", "result", ".",
  "position", ">=", "scan", ".", "position", ")", ";", "pragma", "loop_invariant", "(", "static", "=>", "body_tail_model", "(", "text", ",", "context", ",",
  "scan", ",", "stop", ",", "catalog", ",", "procedure_catalog", ")", "=", "body_tail_model", "(", "text", ",", "context", ",", "result", ",", "stop",
  ",", "catalog", ",", "procedure_catalog", ")", ")", ";", "pragma", "loop_variant", "(", "increases", "=>", "result", ".", "position", ")", ";", "declare",
  "next", ":", "constant", "body_scan", "(", "scan", ".", "count", ")", ":=", "statement_body", "(", "text", ",", "context", ",", "result", ",",
  "catalog", ",", "procedure_catalog", ")", "with", "ghost", "=>", "static", ";", "tail", ":", "constant", "body_scan", "(", "scan", ".", "count", ")",
  ":=", "body_tail_model", "(", "text", ",", "context", ",", "result", ",", "stop", ",", "catalog", ",", "procedure_catalog", ")", "with", "ghost", "=>",
  "static", ";", "begin", "pragma", "assert", "(", "static", "=>", "tail", "=", "body_tail_model", "(", "text", ",", "context", ",", "result", ",",
  "stop", ",", "catalog", ",", "procedure_catalog", ")", "and", "then", "tail", "=", "(", "if", "next", ".", "position", "<=", "result", ".",
  "position", "then", "invalid_body_model", "(", "next", ")", "else", "body_tail_model", "(", "text", ",", "context", ",", "next", ",", "stop", ",", "catalog",
  ",", "procedure_catalog", ")", ")", ")", ";", "before", ":=", "result", ".", "position", ";", "result", ":=", "statement_body", "(", "text", ",",
  "context", ",", "result", ",", "catalog", ",", "procedure_catalog", ")", ";", "pragma", "assert", "(", "static", "=>", "body_tail_model", "(", "text", ",",
  "context", ",", "scan", ",", "stop", ",", "catalog", ",", "procedure_catalog", ")", "=", "(", "if", "result", ".", "position", "<=", "before",
  "then", "invalid_body_model", "(", "result", ")", "else", "body_tail_model", "(", "text", ",", "context", ",", "result", ",", "stop", ",", "catalog", ",",
  "procedure_catalog", ")", ")", ")", ";", "if", "result", ".", "position", "<=", "before", "then", "pragma", "assert", "(", "static", "=>", "invalid_body",
  "(", "result", ")", "=", "body_tail_model", "(", "text", ",", "context", ",", "scan", ",", "stop", ",", "catalog", ",", "procedure_catalog", ")",
  ")", ";", "return", "invalid_body", "(", "result", ")", ";", "end", "if", ";", "end", ";", "end", "loop", ";", "declare", "original_tail",
  ":", "constant", "body_scan", "(", "scan", ".", "count", ")", ":=", "body_tail_model", "(", "text", ",", "context", ",", "scan", ",", "stop",
  ",", "catalog", ",", "procedure_catalog", ")", "with", "ghost", "=>", "static", ";", "tail", ":", "constant", "body_scan", "(", "scan", ".", "count",
  ")", ":=", "body_tail_model", "(", "text", ",", "context", ",", "result", ",", "stop", ",", "catalog", ",", "procedure_catalog", ")", "with", "ghost",
  "=>", "static", ";", "begin", "pragma", "assert", "(", "static", "=>", "original_tail", "=", "tail", ")", ";", "if", "result", ".", "position",
  "=", "0", "then", "pragma", "assert", "(", "static", "=>", "tail", "=", "body_tail_model", "(", "text", ",", "context", ",", "result", ",",
  "stop", ",", "catalog", ",", "procedure_catalog", ")", "and", "then", "tail", "=", "invalid_body_model", "(", "result", ")", ")", ";", "pragma", "assert",
  "(", "static", "=>", "invalid_body", "(", "result", ")", "=", "body_tail_model", "(", "text", ",", "context", ",", "scan", ",", "stop", ",",
  "catalog", ",", "procedure_catalog", ")", ")", ";", "return", "invalid_body", "(", "result", ")", ";", "end", "if", ";", "pragma", "assert", "(",
  "static", "=>", "tail", "=", "body_tail_model", "(", "text", ",", "context", ",", "result", ",", "stop", ",", "catalog", ",", "procedure_catalog", ")",
  "and", "then", "tail", "=", "result", ")", ";", "lemma_flow_equality", "(", "original_tail", ".", "facts", ",", "tail", ".", "facts", ")", ";",
  "lemma_flow_equality", "(", "tail", ".", "facts", ",", "result", ".", "facts", ")", ";", "pragma", "assert", "(", "static", "=>", "original_tail", "=",
  "result", ")", ";", "pragma", "assert", "(", "static", "=>", "result", "=", "body_tail_model", "(", "text", ",", "context", ",", "scan", ",",
  "stop", ",", "catalog", ",", "procedure_catalog", ")", ")", ";", "return", "result", ";", "end", ";", "end", "body_tail", ";"]

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem rendered : implementation.render = bodyTokens := by
  kernel_exact (Eq.refl bodyTokens)

set_option maxHeartbeats 10000000

theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  tree := by decide +kernel
  body := by
    refine Eq.trans ?_ (congrArg some rendered.symm)
    decide +kernel
  ghost := by decide +kernel

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.OrdinaryTailSource
