module

public import Silver.PackageLibrarySafety

@[expose] public section

namespace Silver.Packages
open ScalarFunctions (Frame Value Actual ArgumentsFit)
open ScalarProcedures (World)

/-- Retained scalar procedures can inspect validity, including in nested calls.
Their frame grammar excludes expressions that inspect the selected input bytes. -/
def SharedEnvironment.SameValidity (environment : SharedEnvironment) : Prop :=
  ∀ identity (left right : World), left.valid = right.valid → ∀ globals inputs,
    environment.procedures identity left globals inputs = environment.procedures identity right globals inputs

private theorem condition_same_validity {left right : World} (same : left.valid = right.valid)
    (condition : Predicate.Condition) {permission : Bool}
    (framed : ScalarFunctions.frameCondition [] condition permission = true) (frame : Frame) :
    condition.evaluate Bindings.emptyValues left.input left.valid frame.integers frame.booleans =
      condition.evaluate Bindings.emptyValues right.input right.valid frame.integers frame.booleans := by
  induction condition with
  | inputValid => exact same
  | booleanLiteral | booleanName | scalarCompare => rfl
  | stringCompare | lengthCompare | characterCompare | booleanArrayRead =>
    simp [ScalarFunctions.frameCondition] at framed
  | parenthesized inner ih | negated inner ih =>
    simp only [Predicate.Condition.evaluate, ih framed]
  | andThen first next ih₁ ih₂ | orElse first next ih₁ ih₂
  | eager _ first next ih₁ ih₂ | booleanCompare _ first next ih₁ ih₂ =>
    have parts := Bool.and_eq_true_iff.mp framed
    simp only [Predicate.Condition.evaluate, ih₁ parts.1, ih₂ parts.2]

private theorem actuals_same_validity {left right : World} (same : left.valid = right.valid)
    (state : SharedState) (layout : FrameLayout) (actuals : List Actual) {permission : Bool}
    (framed : ∀ actual ∈ actuals, ScalarFunctions.frameActual [] actual permission = true) :
    state.actuals left layout actuals = state.actuals right layout actuals := by
  apply List.map_congr_left
  intro actual member
  cases actual with
  | integer | array => rfl
  | boolean condition =>
    exact congrArg Value.boolean (condition_same_validity same condition (framed _ member) (state.view layout))

mutual
  private theorem statement_same_validity {environment : SharedEnvironment}
      (previous : environment.SameValidity) {left right : World} (same : left.valid = right.valid)
      (layout : FrameLayout) (state : SharedState) (item : Predicate.Statement) {permission : Bool}
      (framed : ScalarProcedures.frameStatement [] item permission = true) :
      executeSharedStatement environment left layout state item = executeSharedStatement environment right layout state item := by
    cases item with
    | simple item => cases item <;> simp only [executeSharedStatement]
    | scalarAssign | arrayAssign | booleanArrayAssign | arrayLoop | reject => simp only [executeSharedStatement]
    | booleanAssign update =>
      simp only [ScalarProcedures.frameStatement] at framed
      simp only [executeSharedStatement, condition_same_validity same update.value framed (state.view layout)]
    | callAssign update =>
      simp only [ScalarProcedures.frameStatement] at framed
      have inputs := actuals_same_validity same state layout update.call.actuals (List.all_eq_true.mp framed)
      simp only [executeSharedStatement, SharedState.functionAssignment, inputs]
    | procedureCall call =>
      simp only [ScalarProcedures.frameStatement] at framed
      cases found : resolveProcedure environment.signatures call with
      | none => simp only [executeSharedStatement, SharedState.procedureCall, found]
      | some resolved =>
        have inputs := actuals_same_validity same state layout resolved.actuals.inputs
          (procedure_inputs_scalar found (List.all_eq_true.mp framed))
        simp only [executeSharedStatement, SharedState.procedureCall, found, inputs,
          previous call.callee left right same state.globals]
    | choice condition yes no =>
      simp only [ScalarProcedures.frameStatement, Bool.and_eq_true] at framed
      simp only [executeSharedStatement, condition_same_validity same condition framed.1.1 (state.view layout),
        statements_same_validity previous same layout state yes framed.1.2,
        statements_same_validity previous same layout state no framed.2]
    | forLoop index reverse lower upper body =>
      simp only [ScalarProcedures.frameStatement, Bool.and_eq_true] at framed
      simp only [executeSharedStatement]
      apply congrArg (fun step => (Integer.iterationValues reverse
        (lower.evaluate (state.view layout).integers) (upper.evaluate (state.view layout).integers)).foldl step state)
      funext current value
      let place := layout.place (.integer index)
      exact congrArg (fun result : SharedState => result.write place (current.read place))
        (statements_same_validity previous same layout (current.write place (.integer value)) body framed.2)
  termination_by sizeOf item

  private theorem statements_same_validity {environment : SharedEnvironment}
      (previous : environment.SameValidity) {left right : World} (same : left.valid = right.valid)
      (layout : FrameLayout) (state : SharedState) (items : List Predicate.Statement) {permission : Bool}
      (framed : ScalarProcedures.frameStatements [] items permission = true) :
      executeSharedStatements environment left layout state items = executeSharedStatements environment right layout state items := by
    cases items with
    | nil => simp only [executeSharedStatements]
    | cons first rest =>
      simp only [ScalarProcedures.frameStatements, Bool.and_eq_true] at framed
      simp only [executeSharedStatements, statement_same_validity previous same layout state first framed.1]
      exact statements_same_validity previous same layout _ rest framed.2
  termination_by sizeOf items
end

theorem RoutineDefinition.execute_same_validity {environment : SharedEnvironment}
    (previous : environment.SameValidity) {earlier : EffectEnvironment} {definition : RoutineDefinition} {effects : Effects}
    (inferred : definition.inferEffects earlier = some effects) {left right : World} (same : left.valid = right.valid)
    (globals : Frame) (inputs : List Value) :
    definition.execute environment left globals inputs = definition.execute environment right globals inputs := by
  have parts := definition.inferEffects_sound inferred
  obtain ⟨_, _, framed, _⟩ := parts.body
  have bodyWorlds : (definition.bodyWorld left).valid = (definition.bodyWorld right).valid := by
    by_cases proc : definition.signature.procedureSignature.isSome = true <;> simp [RoutineDefinition.bodyWorld, proc, same]
  have frames : definition.executeFrame environment left globals inputs = definition.executeFrame environment right globals inputs :=
    statements_same_validity previous bodyWorlds definition.layout _ definition.body framed
  simp only [RoutineDefinition.execute, frames]
  rw [actuals_same_validity bodyWorlds _ definition.layout definition.results (permission := false) parts.results]

theorem SharedEnvironment.empty_sameValidity : SharedEnvironment.empty.SameValidity := by
  intro identity left right same globals inputs
  rfl

theorem SharedEnvironment.SameValidity.append {environment : SharedEnvironment} (previous : environment.SameValidity)
    {earlier : EffectEnvironment} {definition : RoutineDefinition} {effects : Effects}
    (inferred : definition.inferEffects earlier = some effects) : (environment.append definition).SameValidity := by
  intro identity left right same globals inputs
  by_cases slot : identity = environment.signatures.length + 1
  · cases kind : definition.signature with
    | function => simp only [SharedEnvironment.append, slot, ↓reduceIte, kind]
    | procedure => simpa only [SharedEnvironment.append, slot, ↓reduceIte, kind] using
        definition.execute_same_validity previous inferred same globals inputs
  · simpa only [SharedEnvironment.append, slot, ↓reduceIte] using previous identity left right same globals inputs

theorem buildLibraryFrom_sameValidity {initial final : RoutineLibrary} {definitions : List RoutineDefinition}
    (previous : initial.environment.SameValidity) (built : buildLibraryFrom initial definitions = some final) :
    final.environment.SameValidity := by
  induction definitions generalizing initial with
  | nil => cases Option.some.inj built; exact previous
  | cons definition rest ih =>
    simp only [buildLibraryFrom, RoutineLibrary.extend, Option.bind_eq_some_iff, Option.map_eq_some_iff] at built
    obtain ⟨next, ⟨effects, inferred, rfl⟩, remaining⟩ := built
    exact ih (previous.append inferred) remaining

/-- The abstract Main statement theorems quantify over arbitrary path contexts
and byte lists. These are the callable result types at each such input. -/
structure SharedEnvironment.ApplicationTypes (environment : SharedEnvironment) (schema : StateSchema) : Prop where
  functions : ∀ identity signature, lookupRoutine environment.signatures identity = some (.function signature) →
    ∀ globals, schema.Fits globals → ∀ inputs, ArgumentsFit signature.formals inputs →
      signature.result.Contains (environment.functions identity globals inputs)
  procedures : ∀ identity signature, lookupRoutine environment.signatures identity = some (.procedure signature) →
    ∀ world globals, schema.Fits globals → ∀ inputs, ArgumentsFit (ScalarProcedures.inputTypes signature.formals) inputs →
      schema.Fits (environment.procedures identity world globals inputs).1 ∧
        ArgumentsFit (ScalarProcedures.outputTypes signature.formals) (environment.procedures identity world globals inputs).2

theorem SharedEnvironment.Typed.applicationTypes {environment : SharedEnvironment} {schema : StateSchema}
    (typed : environment.Typed schema) (stable : environment.SameValidity) : environment.ApplicationTypes schema := by
  refine ⟨typed.functions, ?_⟩
  intro identity signature found world globals fitting inputs inputsFit
  let comparison : World := ⟨[], world.valid⟩
  have admitted : comparison.Fits := by
    cases validity : world.valid with
    | false => simpa only [comparison, World.Fits, validity, List.length_nil] using
        PathFacts.Context.initial_invalid maxSourceLength false
    | true => simpa only [comparison, World.Fits, validity, List.length_nil] using
        PathFacts.Context.initial_valid (capacity := maxSourceLength) (Nat.zero_le _) false
  rw [stable identity world comparison rfl globals inputs]
  exact typed.procedures identity signature found comparison admitted globals fitting inputs inputsFit

end Silver.Packages
