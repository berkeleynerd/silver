module

public import Silver.ProcedureDeclarationHelperSource
public import Silver.ScalarCallOutputPrefixModelSource

@[expose] public section

namespace Silver.Compose.ProcedureDeclarationNative.HelperSourceChecks
open Silver.SourceBridge

/-- These four unchanged trees select the parameter and input-frame helpers.
The catalogue-aware output prefix has its own interpreted step, model and loop. -/
abbrev CoreTrees : Prop :=
  procedureParameterStepBody.wellFormed = true ∧ procedureParameterStepBody.scoped stateScope = true ∧
  procedureParametersModelBody.wellFormed = true ∧ procedureParametersModelBody.scoped stateScope = true ∧
  appendProcedureParameterBody.wellFormed = true ∧ appendProcedureParameterBody.scoped appendScope = true ∧
  procedureInputFrameModelBody.wellFormed = true ∧ procedureInputFrameModelBody.scoped frameScope = true

theorem core_trees : CoreTrees := by
  obtain ⟨a, b, c, d, e, f, g, h, _⟩ := checked_helper_trees
  exact ⟨a, b, c, d, e, f, g, h⟩

def CoreName (name : String) : Prop :=
  name ≠ "procedure_prefix_step" ∧ name ≠ "procedure_prefix_model" ∧ name ≠ "procedure_prefix"

structure CoreChecked (tokens : List String) : Prop where
  trees : CoreTrees
  headers : ∀ item ∈ headers, CoreName item.1 → functionHeader item.1 item.2.1 tokens = some item.2.2
  expressions : ∀ item ∈ expressions, CoreName item.1 → expressionDeclaration item.1 tokens = some (item.2.1, item.2.2)
  ordinary : ∀ item ∈ ordinary, CoreName item.1 → BooleanDeclarationNative.SourceChecks.ordinaryFunction item.1 tokens = some item.2
  loops : ∀ item ∈ loops, CoreName item.1 → BooleanDeclarationNative.SourceChecks.ordinaryFunction item.1 tokens = some item.2
  stepResult : Silver.Lexical.SourceBridge.recordDeclaration "procedure_parameter_step_result" tokens =
    some ["record", "state", ":", "parser_state", ";", "closed", ":", "boolean", ";", "end", "record"]
  parameterCursor : Silver.Lexical.SourceBridge.subtypeDeclaration "procedure_parameter_cursor" tokens =
    some ["positive", "range", "1", "..", "procedures", ".", "max_formals", "+", "1"]

structure CurrentChecked (tokens : List String) : Prop extends CoreChecked tokens where
  prefixStep : ScalarFunctions.Occurrence.Mixed.OutputPrefix.Checked tokens
  prefixModel : ScalarFunctions.Occurrence.Mixed.OutputPrefix.Model.Checked tokens
  prefixLoop : ScalarFunctions.Occurrence.Mixed.OutputPrefix.PrefixChecked tokens

end Silver.Compose.ProcedureDeclarationNative.HelperSourceChecks
