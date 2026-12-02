module

public import Silver.FunctionDeclarationSource
public import Silver.FunctionVisibilitySource
public import Silver.PredicateFunctionCallSource
public import Silver.PredicateAssociationWholeSourceCandidate
public import Silver.ReviewedOutputShape
import Silver.FunctionSourceParts.FunctionRemainingExpectedTokens
meta import Silver.CertificateWitness
import all Init.Data.Repr

public import Silver.FunctionSourceParts.DeclarationHeaderFunctionTypeAtSpec
public import Silver.FunctionSourceParts.DeclarationHeaderFunctionTypeAtImpl
public import Silver.FunctionSourceParts.DeclarationHeaderParameterStepSpec
public import Silver.FunctionSourceParts.DeclarationHeaderParameterStepImpl
public import Silver.FunctionSourceParts.DeclarationHeaderParametersModelSpec
public import Silver.FunctionSourceParts.DeclarationHeaderParametersModelImpl
public import Silver.FunctionSourceParts.DeclarationHeaderParametersAtSpec
public import Silver.FunctionSourceParts.DeclarationHeaderParametersAtImpl
public import Silver.FunctionSourceParts.DeclarationHeaderAppendParameterImpl
public import Silver.FunctionSourceParts.DeclarationHeaderParameterFrameModelSpec
public import Silver.FunctionSourceParts.DeclarationHeaderParameterFrameModelImpl
public import Silver.FunctionSourceParts.DeclarationHeaderParameterFrameSpec
public import Silver.FunctionSourceParts.DeclarationHeaderParameterFrameImpl
public import Silver.FunctionSourceParts.DeclarationHeaderFunctionDeclarationAtSpec
public import Silver.FunctionSourceParts.DeclarationHeaderFunctionDeclarationAtImpl
public import Silver.FunctionSourceParts.DeclarationExpressionFunctionTypeAt
public import Silver.FunctionSourceParts.DeclarationExpressionParameterStep
public import Silver.FunctionSourceParts.DeclarationExpressionParametersModel
public import Silver.FunctionSourceParts.DeclarationExpressionAppendParameter
public import Silver.FunctionSourceParts.DeclarationExpressionParameterFrameModel
public import Silver.FunctionSourceParts.DeclarationOrdinaryFunctionDeclarationAt
public import Silver.FunctionSourceParts.DeclarationLoopParametersAt
public import Silver.FunctionSourceParts.DeclarationLoopParameterFrame
public import Silver.FunctionSourceParts.DeclarationTypeResult
public import Silver.FunctionSourceParts.DeclarationStepResult
public import Silver.FunctionSourceParts.DeclarationParameterCursor
public import Silver.FunctionSourceParts.VisibilityFunctionHides
public import Silver.FunctionSourceParts.VisibilityFunctionHidesHeader
public import Silver.FunctionSourceParts.VisibilityFormalHides
public import Silver.FunctionSourceParts.VisibilityFormalHidesHeader
public import Silver.FunctionSourceParts.VisibilityHiddenWord
public import Silver.FunctionSourceParts.VisibilityHiddenWordHeader
public import Silver.FunctionSourceParts.VisibilityHiddenOuter
public import Silver.FunctionSourceParts.VisibilityHiddenOuterHeader
public import Silver.FunctionSourceParts.VisibilityHideName
public import Silver.FunctionSourceParts.VisibilityHideNameHeader
public import Silver.FunctionSourceParts.CallsIncludedImpl
public import Silver.FunctionSourceParts.CallsIncludedBody
public import Silver.FunctionSourceParts.CallsArrayActual

public import Silver.FunctionSourceParts.DeclarationExpressionAppendArrayParameterModel
public import Silver.FunctionSourceParts.DeclarationExpressionFormalTypeAt
public import Silver.FunctionSourceParts.DeclarationHeaderAppendArrayParameterImpl
public import Silver.FunctionSourceParts.DeclarationHeaderAppendArrayParameterModelImpl
public import Silver.FunctionSourceParts.DeclarationHeaderAppendArrayParameterModelSpec
public import Silver.FunctionSourceParts.DeclarationHeaderAppendArrayParameterSpec
public import Silver.FunctionSourceParts.DeclarationHeaderFormalTypeAtImpl
public import Silver.FunctionSourceParts.DeclarationHeaderFormalTypeAtSpec
public import Silver.FunctionSourceParts.DeclarationOrdinaryAppendArrayParameter

@[expose] public section

/-! The retained declarations provide the source-selected parameter readers,
visibility tables and the original declaration wrapper. The current local
initializers, function body, return and call dispatch have separate physical
readers carrying the catalogue and the read effect. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.FunctionDeclarationNative.SourceChecks
open Silver.SourceBridge

def retainedName (name : String) : Bool :=
  ["function_type_at", "formal_type_at", "parameter_step", "parameters_model", "parameters_at",
   "append_parameter", "append_array_parameter_model", "append_array_parameter", "parameter_frame_model",
   "parameter_frame", "function_declaration_at"].contains name

structure Retained (tokens : List String) : Prop where
  trees : CheckedTrees
  metadataAppend : procedureHeader "lemma_function_metadata_append" "is" tokens = some metadataAppendHeader
  headers : ∀ item ∈ headers, retainedName item.1 = true → functionHeader item.1 item.2.1 tokens = some item.2.2
  expressions : ∀ item ∈ expressions, retainedName item.1 = true → expressionDeclaration item.1 tokens = some (item.2.1, item.2.2)
  ordinary : ∀ item ∈ ordinary, retainedName item.1 = true → BooleanDeclarationNative.SourceChecks.ordinaryFunction item.1 tokens = some item.2
  loops : ∀ item ∈ loops, retainedName item.1 = true → BooleanDeclarationNative.SourceChecks.ordinaryFunction item.1 tokens = some item.2
  typeResult : Silver.Lexical.SourceBridge.recordDeclaration "function_type_result" tokens =
    some (expectedTokens "record After : Literal_Position; Kind : Functions.Scalar_Kind; Bounds : Scalars.Interval; Type_Id : Array_Bindings.Type_Count := 0; end record")
  stepResult : Silver.Lexical.SourceBridge.recordDeclaration "parameter_step_result" tokens =
    some (expectedTokens "record State : Parser_State; Closed : Boolean; end record")
  parameterCursor : Silver.Lexical.SourceBridge.subtypeDeclaration "parameter_cursor" tokens =
    some (expectedTokens "Positive range 1 .. Functions.Max_Formals + 1")

end Silver.Compose.FunctionDeclarationNative.SourceChecks

namespace Silver.Predicate.FunctionCallNative.SourceChecks
open Silver.SourceBridge

structure RetainedInputs (tokens : List String) : Prop where
  trees : includedBody.wellFormed = true ∧ includedBody.scoped [("value", 10), ("bounds", 10)] = true ∧
    arrayActualBody.wellFormed = true ∧ arrayActualBody.scoped [("text", 5), ("context", 6), ("position", 0), ("type_id", 0)] = true
  included_impl : functionHeader "included" "is" tokens =
    some (expectedTokens "(Value, Bounds : Scalars.Interval) return Boolean")
  included_body : Source.expressionBody "included" tokens = some includedBody.render
  arrayActual_spec : functionHeader "array_actual_after" ";" tokens = some arrayActualSpec
  arrayActual_impl : functionHeader "array_actual_after" "is" tokens = some arrayActualImpl
  arrayActual_body : Source.expressionBody "array_actual_after" tokens = some arrayActualBody.render

end Silver.Predicate.FunctionCallNative.SourceChecks

namespace Silver.FunctionSourceCandidate

theorem declarations :
    Compose.FunctionDeclarationNative.SourceChecks.Retained
      Output.SourceShape.outputImplementation where
  trees := Compose.FunctionDeclarationNative.checked_trees
  metadataAppend := by
    unfold Compose.FunctionDeclarationNative.SourceChecks.metadataAppendHeader
    rw [Parts.FunctionRemainingExpectedTokens.metadataAppend]
    kernel_exact (Eq.refl (Silver.SourceBridge.procedureHeader
      "lemma_function_metadata_append" "is" Output.SourceShape.outputImplementation))
  headers := by
    intro item present kept
    simp only [Silver.Compose.FunctionDeclarationNative.SourceChecks.headers, List.mem_cons, List.mem_nil_iff, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Parts.declaration_header_function_type_at_spec
    · exact Parts.declaration_header_function_type_at_impl
    · exact Parts.declaration_header_parameter_step_spec
    · exact Parts.declaration_header_parameter_step_impl
    · exact Parts.declaration_header_parameters_model_spec
    · exact Parts.declaration_header_parameters_model_impl
    · exact Parts.declaration_header_parameters_at_spec
    · exact Parts.declaration_header_parameters_at_impl
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact Parts.declaration_header_append_parameter_impl
    · exact Parts.declaration_header_parameter_frame_model_spec
    · exact Parts.declaration_header_parameter_frame_model_impl
    · exact Parts.declaration_header_parameter_frame_spec
    · exact Parts.declaration_header_parameter_frame_impl
    · contradiction
    · contradiction
    · contradiction
    · contradiction
    · exact Parts.declaration_header_function_declaration_at_spec
    · exact Parts.declaration_header_function_declaration_at_impl
    · exact Parts.declaration_header_formal_type_at_spec
    · exact Parts.declaration_header_formal_type_at_impl
    · exact Parts.declaration_header_append_array_parameter_model_spec
    · exact Parts.declaration_header_append_array_parameter_model_impl
    · exact Parts.declaration_header_append_array_parameter_spec
    · exact Parts.declaration_header_append_array_parameter_impl
  expressions := by
    intro item present kept
    simp only [Silver.Compose.FunctionDeclarationNative.SourceChecks.expressions, List.mem_cons, List.mem_nil_iff, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Parts.declaration_expression_function_type_at
    · exact Parts.declaration_expression_parameter_step
    · exact Parts.declaration_expression_parameters_model
    · contradiction
    · contradiction
    · exact Parts.declaration_expression_append_parameter
    · exact Parts.declaration_expression_parameter_frame_model
    · exact Parts.declaration_expression_formal_type_at
    · exact Parts.declaration_expression_append_array_parameter_model
  ordinary := by
    intro item present kept
    simp only [Silver.Compose.FunctionDeclarationNative.SourceChecks.ordinary, List.mem_cons, List.mem_nil_iff, or_false] at present
    rcases present with rfl | rfl | rfl | rfl
    · contradiction
    · contradiction
    · exact Parts.declaration_ordinary_function_declaration_at
    · exact Parts.declaration_ordinary_append_array_parameter
  loops := by
    intro item present kept
    simp only [Silver.Compose.FunctionDeclarationNative.SourceChecks.loops, List.mem_cons, List.mem_nil_iff, or_false] at present
    rcases present with rfl | rfl | rfl
    · exact Parts.declaration_loop_parameters_at
    · contradiction
    · exact Parts.declaration_loop_parameter_frame
  typeResult := Parts.declaration_typeResult
  stepResult := Parts.declaration_stepResult
  parameterCursor := Parts.declaration_parameterCursor

theorem visibility :
    Compose.FunctionVisibilityNative.SourceChecks.Checked
      Output.SourceShape.outputImplementation where
  trees := Compose.FunctionVisibilityNative.SourceChecks.checked_trees
  functionHides := Parts.visibility_functionHides
  functionHidesHeader := Parts.visibility_functionHidesHeader
  formalHides := Parts.visibility_formalHides
  formalHidesHeader := Parts.visibility_formalHidesHeader
  hiddenWord := Parts.visibility_hiddenWord
  hiddenWordHeader := Parts.visibility_hiddenWordHeader
  hiddenOuter := Parts.visibility_hiddenOuter
  hiddenOuterHeader := Parts.visibility_hiddenOuterHeader
  hideName := Parts.visibility_hideName
  hideNameHeader := Parts.visibility_hideNameHeader

theorem inputs : Predicate.FunctionCallNative.SourceChecks.RetainedInputs Output.SourceShape.outputImplementation where
  trees := by
    have h := Predicate.FunctionCallNative.checked_trees
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  included_impl := Parts.calls_included_impl
  included_body := Parts.calls_included_body
  arrayActual_spec := Parts.calls_arrayActual_spec
  arrayActual_impl := Parts.calls_arrayActual_impl
  arrayActual_body := Parts.calls_arrayActual_body

end Silver.FunctionSourceCandidate
