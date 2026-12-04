module

public import Silver.ComposeBooleanArraySource
public import Silver.ScalarInitializerArrayObjectSource
public import Silver.ReviewedOutputShape
import all Init.Data.Repr

@[expose] public section

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.Compose.BooleanArraySource
open Silver.SourceBridge ScalarFunctions.Initializers

section
open NativeArrayModels

private theorem models_putHeader :
    functionHeader "put_array_value" "is" Output.SourceShape.outputImplementation = some (expectedTokens "(State : Parser_State; Value : Scalars.Interval; Queries_Validity : Boolean) return Parser_State") := by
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

section
open NativeArrayModels

private theorem contracts_integerModel :
    functionHeader Kind.integer.model ";" Output.SourceShape.outputImplementation = some Kind.integer.modelContract := by
  decide +kernel

private theorem contracts_integerExecutable :
    functionHeader Kind.integer.executable ";" Output.SourceShape.outputImplementation = some Kind.integer.executableContract := by
  decide +kernel

private theorem contracts_booleanModel :
    functionHeader Kind.boolean.model ";" Output.SourceShape.outputImplementation = some Kind.boolean.modelContract := by
  decide +kernel

private theorem contracts_booleanExecutable :
    functionHeader Kind.boolean.executable ";" Output.SourceShape.outputImplementation = some Kind.boolean.executableContract := by
  decide +kernel

theorem candidate_contracts : NativeArrayModels.Contracts Output.SourceShape.outputImplementation where
  integerModel := contracts_integerModel
  integerExecutable := contracts_integerExecutable
  booleanModel := contracts_booleanModel
  booleanExecutable := contracts_booleanExecutable

end

section
open NativeArrayModels

private theorem workers_integerHeader :
    functionHeader Kind.integer.executable "is" Output.SourceShape.outputImplementation = some Kind.integer.signature := by
  decide +kernel

private theorem workers_integerBody :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction Kind.integer.executable Output.SourceShape.outputImplementation = some Kind.integer.worker := by
  decide +kernel

private theorem workers_booleanHeader :
    functionHeader Kind.boolean.executable "is" Output.SourceShape.outputImplementation = some Kind.boolean.signature := by
  decide +kernel

private theorem workers_booleanBody :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction Kind.boolean.executable Output.SourceShape.outputImplementation = some Kind.boolean.worker := by
  decide +kernel

theorem candidate_workers : NativeArrayModels.Workers Output.SourceShape.outputImplementation where
  integerHeader := workers_integerHeader
  integerBody := workers_integerBody
  booleanHeader := workers_booleanHeader
  booleanBody := workers_booleanBody

end

section
open ArrayObjectSource

private theorem objectSource_modelHeader :
    functionHeader "array_declaration_model" "is" Output.SourceShape.outputImplementation = some signature := by
  decide +kernel

private theorem objectSource_modelSpec :
    functionHeader "array_declaration_model" ";" Output.SourceShape.outputImplementation = some modelContract := by
  decide +kernel

private theorem objectSource_modelBody :
    expressionDeclaration "array_declaration_model" Output.SourceShape.outputImplementation = some (model, []) := by
  decide +kernel

private theorem objectSource_executableHeader :
    functionHeader "array_declaration_at" "is" Output.SourceShape.outputImplementation = some signature := by
  decide +kernel

private theorem objectSource_executableSpec :
    functionHeader "array_declaration_at" ";" Output.SourceShape.outputImplementation = some executableContract := by
  decide +kernel

private theorem objectSource_executableBody :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction "array_declaration_at" Output.SourceShape.outputImplementation = some executable := by
  decide +kernel

private theorem objectSource_equality :
    procedureHeader "lemma_parser_state_equality" "is" Output.SourceShape.outputImplementation = some (expectedTokens
    "(Left, Right : Parser_State) with Ghost => Static, Global => null, Pre => Same_Parser_State (Left, Right), Post => Left = Right and then Same_Parser_State (Left, Right)") := by
  decide +kernel

theorem candidate_objectSource : ArrayObjectSource.Checked Output.SourceShape.outputImplementation where
  modelHeader := objectSource_modelHeader
  modelSpec := objectSource_modelSpec
  modelBody := objectSource_modelBody
  executableHeader := objectSource_executableHeader
  executableSpec := objectSource_executableSpec
  executableBody := objectSource_executableBody
  equality := objectSource_equality

end

section
open NativeArrayReads

private theorem initializer_modelSpec :
    functionHeader "boolean_initializer_model" ";" Output.SourceShape.outputImplementation =
    some (booleanSignature ++ expectedTokens "with Ghost => Static, Global => null," ++ booleanPre ++ expectedTokens "Post =>" ++ booleanBound "boolean_initializer_model") := by
  decide +kernel

private theorem initializer_modelHeader :
    functionHeader "boolean_initializer_model" "is" Output.SourceShape.outputImplementation = some booleanSignature := by
  decide +kernel

private theorem initializer_modelBody :
    expressionDeclaration "boolean_initializer_model" Output.SourceShape.outputImplementation =
    some (["declare"] ++ booleanContext ++ expectedTokens "Value : constant Condition_Result := Condition_Model (Text, Context, Position, Initial_Flow (Context), State.Array_Names.Values, Catalog => Catalog); begin (Value.After, Value.Reads)", []) := by
  decide +kernel

private theorem initializer_resultSpec :
    functionHeader "boolean_initializer" ";" Output.SourceShape.outputImplementation =
    some (booleanSignature ++ expectedTokens "with Global => null," ++ booleanPre ++ expectedTokens "Post => (Runtime =>" ++ booleanBound "boolean_initializer" ++
      expectedTokens ", Static => Boolean_Initializer'Result = Boolean_Initializer_Model (Text, State, Position, Mask_First, Mask_After, Catalog))") := by
  decide +kernel

private theorem initializer_resultHeader :
    functionHeader "boolean_initializer" "is" Output.SourceShape.outputImplementation = some booleanSignature := by
  decide +kernel

private theorem initializer_resultBody :
    BooleanDeclarationNative.SourceChecks.ordinaryFunction "boolean_initializer" Output.SourceShape.outputImplementation =
    some (booleanContext ++ expectedTokens "Value : Condition_Result (State.Scalar_Names.Count); begin Read_Condition_Into" ++
      expectedTokens "(Text, Context, Position, Initial_Flow (Context), Value, State.Array_Names.Values, Catalog => Catalog); return (Value.After, Value.Reads); end Boolean_Initializer;") := by
  decide +kernel

theorem candidate_initializer : NativeArrayReads.Checked Output.SourceShape.outputImplementation where
  modelSpec := initializer_modelSpec
  modelHeader := initializer_modelHeader
  modelBody := initializer_modelBody
  initializerSpec := initializer_resultSpec
  initializerHeader := initializer_resultHeader
  initializerBody := initializer_resultBody

end

theorem candidate_checked : Checked Output.SourceShape.outputImplementation where
  initializer := candidate_initializer
  body := candidate_models.booleanModel
  modelSpec := candidate_contracts.booleanModel
  modelImpl := candidate_models.booleanHeader
  executableSpec := candidate_contracts.booleanExecutable
  executableImpl := candidate_workers.booleanHeader

end Silver.Compose.BooleanArraySource
