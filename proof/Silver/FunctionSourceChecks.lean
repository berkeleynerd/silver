module

public import Silver.FunctionBindingsSourceChecks
public import Silver.FunctionSourceCandidate
public import Silver.OutputSourceBridge
public import Silver.ScalarCallFunctionInputSourceChecks
public import Silver.ScalarInitializerObjectSourceChecks
public import Silver.ScalarOutputConsumerSourceChecks
public import Silver.ScalarOutputReaderSourceChecks
import all Init.Data.Repr

@[expose] public section

namespace Silver.FunctionSourceChecks
open ScalarFunctions.Occurrence.Mixed SourceBridge

/-- Current declarations and expression calls use the selected catalogue from
the original body. The operand reader carries the mask, array policy and watch
through selector lookup, each formal, the input loop and the final call value. -/
structure CheckedSource : Prop where
  metadata : FunctionBindings.SourceChecks.CheckedSource
  declarations : Compose.FunctionDeclarationNative.SourceChecks.Retained Source.outputBodyTokens
  visibility : Compose.FunctionVisibilityNative.SourceChecks.Checked Source.outputBodyTokens
  associations : Predicate.AssociationNative.SourceChecks.LocalChecked Source.outputBodyTokens
  primitiveInputs : Predicate.FunctionCallNative.SourceChecks.RetainedInputs Source.outputBodyTokens
  catalogs : RoutineCatalogNative.Checked Source.outputBodyTokens
  locals : ScalarFunctions.Initializers.ClosedPhysical.Source.Checked Source.outputBodyTokens
  block : FunctionBodyNative.Checked Source.outputBodyTokens
  declaration : FunctionBodyNative.DeclarationChecked Source.outputBodyTokens
  expression : ScalarFunctions.ExpressionFunctions.NativeBody.Checked Source.outputBodyTokens
  returns : RoutineReturn.Checked Source.outputBodyTokens
  head : FunctionHeadNative.Checked Source.outputBodyTokens
  formals : FunctionHeadNative.FormalsChecked Source.outputBodyTokens
  groups : GroupScan.Native.Checked Source.outputBodyTokens
  input : NativeInput.Checked Source.outputBodyTokens
  step : NativeArguments.StepChecked Source.outputBodyTokens
  loop : NativeArguments.LoopChecked Source.outputBodyTokens
  contracts : NativeArguments.ContractsChecked Source.outputBodyTokens
  calls : UserCall.Checked Source.outputBodyTokens
  effects : ScalarExpression.Native.OutputReadEffects.Checked Source.outputBodyTokens

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem checked_source : CheckedSource where
  metadata := FunctionBindings.SourceChecks.checked_source
  declarations := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact FunctionSourceCandidate.declarations
  visibility := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact FunctionSourceCandidate.visibility
  associations := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact PredicateAssociationWholeSourceCandidate.checked
  primitiveInputs := by
    rw [Output.SourceBridge.actual_complete_shape.2.1]
    exact FunctionSourceCandidate.inputs
  catalogs := RoutineCatalogNative.actual_checked
  locals := ScalarFunctions.Initializers.ClosedPhysical.Source.actual_checked
  block := FunctionBodyNative.actual_checked
  declaration := FunctionBodyNative.actual_declaration_checked
  expression := ScalarFunctions.ExpressionFunctions.NativeBody.actual_checked
  returns := RoutineReturn.actual_checked
  head := FunctionHeadNative.actual_checked
  formals := FunctionHeadNative.actual_formals_checked
  groups := GroupScan.Native.actual_checked
  input := NativeInput.actual_checked
  step := NativeArguments.actual_step_checked
  loop := NativeArguments.actual_loop_checked
  contracts := NativeArguments.actual_contracts_checked
  calls := UserCall.actual_checked
  effects := ScalarExpression.Native.OutputReadEffects.actual_checked

end Silver.FunctionSourceChecks
