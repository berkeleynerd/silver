module

public import Silver.OutputBodyCertificate
public import Silver.ScalarControlOrdinarySourceRendering
public import Silver.PredicateBodyCandidates
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative

/-- Current catalogue-aware scanner contracts and bodies, including effect
accumulation at every conditional read. These are the same command trees
interpreted by the physical ordinary scanner. -/
theorem actual_checked : Checked Silver.Source.outputBodyTokens where
  statementSpec := by decide +kernel
  statementSignature := by decide +kernel
  statementBody := by rw [dispatch_render, rendered_statement_body]; decide +kernel
  loopSpec := by decide +kernel
  loopSignature := by decide +kernel
  conditionalSpec := by decide +kernel
  conditionalSignature := by decide +kernel
  conditional := by rw [Rendering.conditional_render]; decide +kernel
  alternativeSpec := by decide +kernel
  alternativeSignature := by decide +kernel
  alternative := by rw [Rendering.alternative_render]; decide +kernel
  modelContract := by decide +kernel
  modelSignature := by decide +kernel
  modelBody := by rw [rendered_body_tail_model]; decide +kernel
  tailContract := by decide +kernel
  tailSignature := by decide +kernel
  readContract := by
    simp only [readSpec, readContractBody, ModelExpr.render, ModelExpr.renderElse,
      ScanExpr.render, Test.render, StopRef.render]
    decide +kernel
  readSignature := by decide +kernel
  readBody := by rw [Rendering.read_render]; decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
