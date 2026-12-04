module

public import Silver.ApplicationPackageModelImportsLibrariesBoolean
public import Silver.ApplicationPackageRoutineFrameLibraries
public import Silver.ApplicationPackageCompletionLeafLibraries
public import Silver.ApplicationPackageMainDeclarationImports
public import Silver.ApplicationPackageRecursiveSourceImports
public import Silver.PredicateInheritedReady

@[expose] public section

namespace Silver.ApplicationPackageOriginal.Actual.ModelLibraries
open Compose Compose.Expressions

private theorem helpers : HelperEquations Compose.Expressions.modelCalls
    (domain := Predicate.OuterReadiness.domain) :=
  Compose.SourceBridge.interpreted_equations _ Predicate.InheritedReady.model_interpreted

private theorem lexical : Compose.Lexical.Meaning Compose.Expressions.modelCalls.primitive :=
  Compose.Lexical.interpreted_primitives Guarded.Expressions.modelCalls fixedAt Compose.Lexical.model_interpreted

def shared : ApplicationPackageImports.Imports where
  composed := Compose.Expressions.modelCalls
  domain := Predicate.OuterReadiness.domain
  inherited := by exact helpers.toRawHelperEquations
  lexical := Guarded.Expressions.modelCalls
  token := fixedAt
  lexicalSource := Compose.Lexical.model_interpreted
  packages := PackageBindings.Native.modelCalls
  packagePrimitives := PackageBindings.Native.model_primitives
  packageEquations := PackageBindings.Native.model_equations

def names : ApplicationPackageDeclarations.NameLibraries where
  shared := shared
  header := {
    calls := FunctionDeclarationNative.modelCalls
    metadata := FunctionBindings.Native.modelCalls
    visibility := FunctionDeclarationNative.modelVisibility
    equations := FunctionDeclarationNative.model_header_equations
    domain := ⟨fun _ _ => ⟨fun v => ⟨v.base, v.ready, v.bounds⟩, fun v => ⟨v.base, v.ready, v.bounds⟩⟩⟩
    functions := FunctionBindings.SourceBridge.interpreted_complete _ FunctionBindings.SourceBridge.model_interpreted
    primitives := FunctionDeclarationNative.model_visibility_primitives
    visibilitySource := FunctionDeclarationNative.model_visibility_equations
    links := FunctionDeclarationNative.model_links.toHeaderLinks }
  validity := {
    functions := FunctionBindings.Native.modelCalls
    functionSource := FunctionBindings.SourceBridge.model_interpreted
    procedures := ProcedureBindings.Native.modelCalls
    procedureSource := ProcedureBindings.SourceBridge.model_interpreted
    arrays := ArrayBindings.Native.modelCalls
    arraySource := ArrayBindings.SourceBridge.model_interpreted }

def objects : ApplicationPackageDeclarations.ObjectLibraries where
  names := names
  scalar := ScalarExpression.Native.modelCalls
  scalarSource := ScalarExpression.SourceBridge.model_interpreted
  booleanSource := ApplicationPackageDeclarations.BooleanInitializer.modelLibrary

def booleans : BooleanElaboration.Native.SourceImports.Library objects := closedBooleans objects

def routine : ApplicationPackageRoutineFrame.Library where
  names := names
  bodyEnvironment slots := slots.bodyLoop ScalarExpression.maxBindings
  bodySource := ScalarExpression.EnvironmentSourceBridge.model_bodyEnvironment_interpreted
  append := ApplicationPackageDeclarations.AppendContract.result
  appendSource _ _ _ _ _ _ _ := rfl
  scalarInactive _ _ := ScalarExpression.binding [] 0
  booleanInactive _ _ := BooleanBindings.binding [] 0
  bodyInactive _ _ := ScalarExpression.binding [] 0

def declarations : ApplicationPackageMain.DeclarationLibraries where
  identity := {
    boundary := ⟨names, Names.modelCalls, Names.model_interpreted⟩
    outputCalls := Output.Expressions.modelCalls
    output := Output.Expressions.modelPrimitives
    outputSource := Output.Expressions.model_interpreted.primitive }
  helpers := by exact helpers

def inherited : ApplicationPackageBodies.Inherited.Libraries where
  inherited := shared.composed
  domain := shared.domain
  source := shared.inherited
  calls := Predicate.BodyLibraries.modelCalls
  definitions := Predicate.BodyLibraries.model_definitions shared.inherited (by exact lexical)

def effects : ApplicationPackageEffects.Imports where
  packages := shared.packages
  packagePrimitives := shared.packagePrimitives
  packageEquations := shared.packageEquations
  scalars := objects.scalar
  scalarSource := ScalarExpression.HelperSourceBridge.model_interpreted
  booleans := BooleanBindings.SourceBridge.modelSource
  composed := shared.composed
  domain := shared.domain
  inherited := shared.inherited
  nameStep := Predicate.actualNameStep
  nameModel := Predicate.actualNameFree
  nameScan := Predicate.actualNameFree
  nameDefinitions := Predicate.ProcedureNameNative.model_definitions

def actual : ApplicationPackageActual.Library where
  composed := inherited.inherited
  domain := inherited.domain
  inherited := inherited.source
  literals := inherited.calls.literals
  literalSource := inherited.definitions.literals
  integer := inherited.calls.integer
  integerSource := inherited.definitions.literalRefinement
  predicate := inherited.calls.predicate
  predicateLinks := inherited.definitions.libraries
  predicateDefinitions := inherited.definitions.predicates
  predicateContracts := inherited.definitions.predicateContracts
  imports := {Predicate.FunctionCallNative.modelImports with token := shared.composed.function .takeToken}
  importLinks := Predicate.FunctionCallNative.model_imports_links shared.inherited
  calls := Predicate.FunctionCallNative.modelCalls
  assignment text context scan catalog := Predicate.callAssignmentBody text context.model scan catalog
  definitions := Predicate.FunctionCallNative.model_definitions_of_meaning
    (Predicate.FunctionCallNative.imports_meaning shared.inherited Predicate.Native.model_helper_meaning
      inherited.definitions.predicates inherited.definitions.predicateContracts
      (Predicate.FunctionCallNative.model_imports_links shared.inherited))

/-- The original return body calls Take_Token on the fixed return keyword.
Its import dictionary uses the same token function as Actual_After. -/
def returnCalls : FunctionDeclarationNative.Calls
  | .take => shared.composed.function .takeToken
  | symbol => FunctionDeclarationNative.modelCalls symbol

def leaves : ApplicationPackageCompletion.LeafLibraries where
  flow := inherited.flow
  effects := effects
  returns := {
    actual := actual
    calls := returnCalls
    take := rfl
    reader := rfl
    definition := fun text _ context scan mark _ =>
      (FunctionDeclarationNative.returnAfter_imports returnCalls text context scan mark ⟨rfl, rfl⟩).symm }

def validity : ApplicationPackageCalls.ValidityImports.Library where
  calls := ⟨shared.composed, ApplicationPackageCalls.includedCheck,
    ApplicationPackageCalls.flowValidCheck, ApplicationPackageCalls.bodyValidCheck⟩
  domain := shared.domain
  inherited := shared.inherited
  definitions := {
    included := fun locals _ _ => (ApplicationPackageCalls.ValidityNative.included_meaning locals).symm
    flow := fun locals _ _ => (ApplicationPackageCalls.ValidityNative.flow_meaning locals).symm
    body := fun locals _ _ _ => (ApplicationPackageCalls.ValidityNative.body_meaning locals).symm }

def recursive : ApplicationPackageBodies.RecursiveSource.Libraries where
  basic := {
    inherited := inherited
    package := {
      payload := {
        actual := actual
        effects := effects
        procedures := Predicate.ProcedureCallNative.modelCalls
        links := Predicate.ProcedureCallNative.model_imports_links shared.inherited
        definitions := Predicate.ProcedureCallNative.model_definitions }
      validity := validity } }
  lexical := by exact lexical
  stop := ApplicationPackageBodies.StatementImports.StopLibrary.expression inherited

end Silver.ApplicationPackageOriginal.Actual.ModelLibraries
