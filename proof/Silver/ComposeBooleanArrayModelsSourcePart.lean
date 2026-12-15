module

public import Silver.ComposeBooleanArraySource
public import Silver.ScalarInitializerArraySourceNormalization
public import Silver.ReviewedOutputShape
meta import Silver.CertificateWitness
import all Init.Data.Repr

@[expose] public section

/-! Complete source-check group, reused by the composed Boolean-array candidate. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.BooleanArraySource
open Silver.SourceBridge ScalarFunctions.Initializers

section
open NativeArrayModels

private theorem models_putHeader :
    functionHeader "put_array_value" "is" Output.SourceShape.outputImplementation = some (expectedTokens "(State : Parser_State; Value : Scalars.Interval; Reads : Scalar_Expressions.Read_Effect) return Parser_State") := by
  decide +kernel

private theorem models_putExpression :
    expressionDeclaration "put_array_value" Output.SourceShape.outputImplementation = some (putBody, expectedTokens "with Global => null, Pre => State.Array_Names.Used < Array_Bindings.Max_Elements") := by
  decide +kernel

private theorem models_integerHeader :
    functionHeader Kind.integer.model "is" Output.SourceShape.outputImplementation = some Kind.integer.signature := by
  decide +kernel

private theorem models_integerModel :
    expressionDeclaration Kind.integer.model Output.SourceShape.outputImplementation = some (Kind.integer.bodyTokens, []) := by
  decide +kernel

private theorem models_booleanHeader :
    functionHeader Kind.boolean.model "is" Output.SourceShape.outputImplementation = some Kind.boolean.signature := by
  decide +kernel

private theorem models_booleanModel :
    expressionDeclaration Kind.boolean.model Output.SourceShape.outputImplementation = some (Kind.boolean.bodyTokens, []) := by
  decide +kernel

theorem candidate_models : NativeArrayModels.Checked Output.SourceShape.outputImplementation where
  putHeader := models_putHeader
  putExpression := models_putExpression
  integerHeader := models_integerHeader
  integerModel := models_integerModel
  booleanHeader := models_booleanHeader
  booleanModel := models_booleanModel

end

end Silver.Compose.BooleanArraySource
