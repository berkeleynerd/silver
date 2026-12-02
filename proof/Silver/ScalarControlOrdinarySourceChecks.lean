module

public import Silver.OutputBodyCertificate
public import Silver.ScalarControlOrdinarySource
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
  conditional := by
    simp only [functionTokens, render, renderElse, conditionalFunction, Command.list,
      List.foldr_cons, List.foldr_nil]
    decide +kernel
  alternativeSpec := by decide +kernel
  alternativeSignature := by decide +kernel
  alternative := by
    simp only [functionTokens, render, renderElse, alternativeFunction, Command.list,
      List.foldr_cons, List.foldr_nil]
    decide +kernel
  modelContract := by decide +kernel
  modelSignature := by decide +kernel
  modelBody := by rw [rendered_body_tail_model]; decide +kernel
  tailContract := by decide +kernel
  tailSignature := by decide +kernel
  readContract := by decide +kernel
  readSignature := by decide +kernel
  readBody := by
    simp only [functionTokens, render, renderElse, readFunction, Command.list,
      List.foldr_cons, List.foldr_nil]
    decide +kernel

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
