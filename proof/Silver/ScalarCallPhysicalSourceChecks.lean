module

public import Silver.ProtectedOperationSourceChecks

public import Silver.ScalarCallPhysicalSource
public import Silver.ScalarExpressionSourceChecks
public import Silver.ScalarCallFunctionInputSourceChecks
public import Silver.ScalarCallConditionNativeClassifierSourceChecks
public import Silver.ScalarCallConditionNativeLowerSourceChecks
public import Silver.ScalarCallConditionNativeSourceChecks
public import Silver.ScalarOutputTextSourceChecks
public import Silver.FunctionSourceParts.CallsIncludedBody
public import Silver.FunctionSourceParts.CallsArrayActual
public import Silver.PredicateNativeHelpersCandidate
public import Silver.OutputSourceBridge
public import Silver.ScalarFlowWrapperReviewedSource
public import Silver.ComposeContractSourceCandidate

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource

/-- Select each participating helper from the complete Output_Profile token
stream. Checks proved on the reviewed shape are transported through the
whole-file correspondence at the same declarations. -/
theorem actualSources : Sources Silver.Source.outputBodyTokens := by
  let integers := ScalarExpression.SourceChecks.checked_source
  let helpers := Predicate.SourceChecks.NativeHelpersCandidate.checked
  have shape := Output.SourceBridge.actual_complete_shape.2.1
  exact {
    arithmetic := integers.output, grouping := integers.groups, signed := integers.signed,
    atom := integers.atom, index := integers.arrayAtom, binding := integers.bindings,
    integerContracts := ⟨integers.contracts, integers.readPolicy⟩,
    integerLoops := integers.workers,
    arguments := {
      catalog := RoutineCatalogNative.actual_checked, head := FunctionHeadNative.actual_checked,
      getterHead := Packages.ProtectedObjects.Resolution.GetterHead.actual_checked,
      formals := FunctionHeadNative.actual_formals_checked, input := NativeInput.actual_checked,
      step := NativeArguments.actual_step_checked, loop := NativeArguments.actual_loop_checked,
      included := by rw [shape]; exact FunctionSourceCandidate.Parts.calls_included_body
      array := by rw [shape]; exact FunctionSourceCandidate.Parts.calls_arrayActual_body
      effects := integers.effects }
    user := UserCall.actual_checked, callContracts := NativeArguments.actual_contracts_checked,
    leaf := ConditionNative.actual_boolean_leaf,
    relations := {
      classifier := Classifier.actual, groups := GroupScan.Native.actual_checked, head := FunctionHeadNative.actual_checked,
      character := ConditionNative.actual_character, text := NativeText.Contracts.actual_checked,
      literal := NativeText.LiteralSource.actual_checked
      scalars := by rw [shape]; exact helpers.scalarHelpers
      primitiveAdapters := by
        rw [shape]
        exact ⟨Compose.SourceBridge.candidate_adapters.1, Compose.SourceBridge.candidate_adapters.2.1⟩
      wrappers := by rw [shape]; exact FlowWrappers.reviewed_checked }
    models := ConditionNative.actual_relation_models, tail := ConditionNative.actual_tail,
    modelContracts := by rw [shape]; exact helpers.modelContracts
    conditions := ConditionNative.actual_workers, strings := NativeText.WorkerSource.actual_checked }

/-- Both program readers use the same workers while the reached tables
change from invocation to invocation. -/
def actualLibrary (w : PhysicalWorkers) (exec : Execution Silver.Source.outputBodyTokens w)
    (native : NativeContracts Silver.Source.outputBodyTokens w) : PhysicalLibrary :=
  library actualSources exec native

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
