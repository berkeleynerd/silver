module

public import Silver.StepFragment
public import Silver.ProcedureDeclarationHelperSource
import all Init.Data.Repr

@[expose] public section
namespace Silver.Compose.ProcedureDeclarationNative.Relative
open Silver.SourceBridge

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Reuse the two production pins, replacing exactly the declaration's
    source length identifier. The implementation header stays identical. -/
def stepHeader (index : Fin 2) : List String :=
  let entry := HelperSourceChecks.headers.get ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩
  if index.val = 0 then entry.2.2.map fun token =>
      if token = "max_source_length" then "fixture_max_length" else token
    else entry.2.2

structure Shape (tokens : List String) : Prop where
  result : Silver.Lexical.SourceBridge.recordDeclaration "procedure_parameter_step_result" tokens =
    some ["record", "state", ":", "parser_state", ";", "closed", ":", "boolean", ";", "end", "record"]
  declaration : functionHeader "procedure_parameter_step" ";" tokens = some (stepHeader 0)
  implementation : functionHeader "procedure_parameter_step" "is" tokens = some (stepHeader 1)
  body : expressionDeclaration "procedure_parameter_step" tokens = some (procedureParameterStepBody.render, [])
  typed : procedureParameterStepBody.wellFormed = true
  scope : procedureParameterStepBody.scoped stateScope = true

theorem shape : Source.lex Source.stepFragment = some Source.stepFragmentTokens ∧
    Shape Source.stepFragmentTokens :=
  ⟨Source.stepFragmentTokens_correct, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, checked_helper_trees.1, checked_helper_trees.2.1⟩

end Silver.Compose.ProcedureDeclarationNative.Relative
