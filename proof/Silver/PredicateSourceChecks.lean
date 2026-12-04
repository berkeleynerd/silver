module

public import Silver.ComposeSourceBridge
public import Silver.PredicateSourceCandidate
public import Silver.ScalarCallConditionNativeClassifierSourceChecks
public import Silver.PredicateNativePrecedence
public import Silver.PredicateStructuralGuards
public import Silver.FunctionSourceChecks
public import Silver.ProcedureNameSourceChecks
public import Silver.PredicateProcedureCallSourceChecks
public import Silver.ProcedureMetadataSourceChecks
public import Silver.ProcedureCompletedEffectsSource
public import Silver.ProcedureContextOperationsSource

@[expose] public section

/-! Authoritative source extraction reuses the complete reviewed-shape proofs.
The inherited helper source checks and the current predicate profile must both
hold. Equations interpreting domain-bounded calls remain explicit premises of
the semantic source bridge, justified there by verified native call legality. -/
namespace Silver.Predicate.SourceChecks

structure CheckedSource : Prop where
  classifier : ScalarFunctions.Occurrence.Mixed.ConditionNative.Classifier.Checked Source.outputBodyTokens
  helpers : Compose.SourceBridge.CheckedSource
  functions : FunctionSourceChecks.CheckedSource
  procedureAliases : Silver.ProcedureNameSourceChecks.CheckedSource Source.outputBodyTokens
  procedureCalls : Silver.PredicateProcedureCallSourceChecks.CheckedSource Source.outputBodyTokens
  procedureMetadata : ProcedureMetadataNative.SourceChecks.Checked Source.outputSpecTokens Source.outputBodyTokens
  completedEffects : ProcedureEffects.CompletedSource.Checked Source.outputBodyTokens
  operationLookup : OperationLookup.Checked Source.outputBodyTokens
  precedence : Native.WellFormedTrees
  /-- Retained conditional-model tree inventory, independent of current assignments. -/
  legacyScalarBodyPrecedence : ScalarBodyNative.WellFormedTrees
  scalarHelperPrecedence : Native.ScalarHelpers.WellFormedTrees
  adapterPrecedence : Adapter.WellFormedTrees
  scopes : Native.WellScopedTrees
  profile : Checked Source.outputSpecTokens Source.outputBodyTokens

theorem actualSource : CheckedSource where
  classifier := ScalarFunctions.Occurrence.Mixed.ConditionNative.Classifier.actual
  helpers := Compose.SourceBridge.checked_source
  functions := FunctionSourceChecks.checked_source
  procedureAliases := Silver.ProcedureNameSourceChecks.checked_source
  procedureCalls := Silver.PredicateProcedureCallSourceChecks.checked_source
  procedureMetadata := Silver.ProcedureMetadataSourceChecks.checked_source
  completedEffects := ProcedureEffects.CompletedSource.actual
  operationLookup := OperationLookup.actual
  precedence := Native.checked_precedence
  legacyScalarBodyPrecedence := ScalarBodyNative.checked_precedence
  scalarHelperPrecedence := Native.ScalarHelpers.checked_precedence
  adapterPrecedence := Adapter.checked_precedence
  scopes := Native.checked_scopes
  profile := by
    have spec : Source.outputSpecTokens = SourceShape.specTokens :=
      Output.SourceBridge.actual_complete_shape.1
    have body : Source.outputBodyTokens = SourceShape.bodyTokens :=
      Output.SourceBridge.actual_complete_shape.2.1
    rw [spec, body]
    exact candidate_checked

/-- The original predicate checker supplies the pointwise mask comparison. The
procedure source supplies both mask fields of Same_Body and the assertions that
Lemma_Body_Equality must discharge for arbitrary equal native records. -/
theorem authoritative_body_equality :
    ProcedureCallNative.BodyEquality.Checked Source.outputBodyTokens ∧
    SourceBridge.expressionDeclaration "same_state_set" Source.outputBodyTokens =
      some (ProcedureCallNative.BodyEquality.stateComparison.render, ProcedureCallNative.BodyEquality.sameBodyAspects) ∧
    ∀ left right : ProcedureCallNative.BodyEquality.RawBody, left = right →
      (∀ step ∈ ProcedureCallNative.BodyEquality.lemmaSteps, step.obligation left right) ∧
      ProcedureCallNative.BodyEquality.eval ProcedureCallNative.BodyEquality.modelSameFlow left right = true ∧ left = right := by
  refine ⟨actualSource.procedureCalls.bodyEquality, ?_, ProcedureCallNative.BodyEquality.lemma_contract⟩
  exact actualSource.profile.native.same_state_set_body.trans (by decide +kernel)

end Silver.Predicate.SourceChecks
