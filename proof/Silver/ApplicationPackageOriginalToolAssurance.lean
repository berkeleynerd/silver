module

public import Silver.ApplicationPackageOriginalAssurance
public import Silver.ApplicationPackageMainStringBounds
public import Silver.PredicateChecks

@[expose] public section

/-! External-tool completion for the original three-unit application. The
typed inventory is exactly the complete original-source obligation list. Its
bounded-fragment membership is derived from native acceptance; external solver
completion is assumed only for that fragment. Parse and build retain the same
Bundle, and the executable syntax contains no checking or safety certificate. -/
namespace Silver.ApplicationPackageOriginal
open Compose Compose.Expressions Predicate Packages ApplicationPackages
open ApplicationPackageInitializers ApplicationPackageBodies.Recursive
open ApplicationPackageMain ApplicationAdmission

set_option backward.dsimp.instances true

noncomputable def SourceMeaning.checks {library reader packageReaders mainLibrary mainOther mainReaders other sources}
    (source : SourceMeaning library reader packageReaders mainLibrary mainOther mainReaders other sources) :
    List Predicate.Check :=
  (source.package.headerObligations ++
    summaryLibraryObligationsFrom source.parsed.body.info.stateSchema .empty source.package.entries).map
      Predicate.Check.path ++
    ((Predicate.declarationChecks (source.main.headerProgram [])).map Predicate.Check.declaration ++
      (source.main.predicateObligations ++ source.main.booleanDeclarationChecks).map Predicate.Check.path)

theorem SourceMeaning.checks_exact {library reader packageReaders mainLibrary mainOther mainReaders other sources}
    (source : SourceMeaning library reader packageReaders mainLibrary mainOther mainReaders other sources) :
    source.checks.map Predicate.Check.toObligation = source.obligations := by
  simp only [SourceMeaning.checks, SourceMeaning.obligations, MainSyntax.obligations,
    List.map_append, List.map_map]
  rfl

/-- The declaration range fragment needs uniform coefficient domination,
not merely a true Boolean discharge. All remaining schemas carry their exact
source path context and use the derived complete discharge result. -/
theorem SourceMeaning.checks_fragment {library reader packageReaders mainLibrary mainOther mainReaders other sources}
    (source : SourceMeaning library reader packageReaders mainLibrary mainOther mainReaders other sources)
    (native : source.NativeFacts) (checked : source.Checked) (semantic : source.Semantic) :
    ∀ check ∈ source.checks, check.InFragment := by
  have discharged : ∀ check ∈ source.checks, check.discharge = true := by
    intro check member
    have present : check.toObligation ∈ source.checks.map Predicate.Check.toObligation :=
      List.mem_map.mpr ⟨check, member, rfl⟩
    rw [source.checks_exact] at present
    exact (Semantics.discharge_iff _).mp semantic.discharged _ present
  intro check member
  have discharge := discharged check member
  unfold SourceMeaning.checks at member
  rcases List.mem_append.mp member with package | main
  · obtain ⟨schema, _, rfl⟩ := List.mem_map.mp package
    exact discharge
  · rcases List.mem_append.mp main with declaration | path
    · obtain ⟨schema, present, rfl⟩ := List.mem_map.mp declaration
      obtain ⟨fallback, argument⟩ := source.original_argument native
      have declared := original_main_strings_valid source.main.declarations argument checked.entry
      unfold Predicate.declarationChecks at present
      rcases List.mem_append.mp present with ranges | lengths
      · obtain ⟨range, included, rfl⟩ := List.mem_map.mp ranges
        exact ⟨_, by simp [Compose.uniformRangeObligations],
          Compose.declaration_schemas declared range included⟩
      · obtain ⟨length, _, rfl⟩ := List.mem_map.mp lengths
        simpa only [Predicate.Check.InFragment, Compose.Check.InFragment,
          Predicate.Check.discharge, Compose.Check.discharge,
          Compose.LengthObligation.discharge, decide_eq_true_eq] using discharge
    · obtain ⟨schema, _, rfl⟩ := List.mem_map.mp path
      exact discharge

namespace OriginalTools

/-- Native library interpretations and reader identities are configuration,
shared by parsing, generation and the original-source compilation boundary. -/
structure Context where
  completion : ApplicationPackageCompletion.Library
  reader : BooleanElaboration.Native.Reader
  packageReaders : Readers
  main : BodyLibraries
  mainOther : ApplicationPackageMain.Calls
  mainReaders : Readers
  other : ApplicationAdmission.Calls

abbrev Context.Meaning (context : Context) (sources : ApplicationUnits.Bundle) :=
  SourceMeaning context.completion context.reader context.packageReaders context.main
    context.mainOther context.mainReaders context.other sources

/-- Native admission is independent of external generation or proof success. -/
def Context.Admitted (context : Context) (sources : ApplicationUnits.Bundle) : Prop :=
  sources.Representable ∧
    (analyzeApplication (packageCalls context.completion context.reader
      (context.main.calls context.mainOther) context.other) sources).accepted = true

/-- Only original source syntax and the original optional argument are stored.
The Bundle index prevents generation/build from silently replacing its units. -/
structure Program (context : Context) (sources : ApplicationUnits.Bundle) where
  source : context.Meaning sources
  fallback : Source
  argument : MainArgumentAt (textOf sources)
    (argumentFrame (context.main.model context.mainOther) sources
      source.parsed.specification.exports source.parsed.body.info)
    (contextClauses (context.main.model context.mainOther) sources source.parsed.body.info).argumentsWith fallback

variable {context : Context} {sources : ApplicationUnits.Bundle}

theorem Program.admitted (program : Program context sources) (native : program.source.NativeFacts) :
    context.Admitted sources := by
  have same := program.source.parsed.main
  change packageMainAt (context.main.calls context.mainOther) sources
    program.source.parsed.specification.exports program.source.parsed.body.info =
      analyzeApplication (packageCalls context.completion context.reader
        (context.main.calls context.mainOther) context.other) sources at same
  exact ⟨native.valid.1, same ▸ native.mainAccepted⟩

noncomputable def Program.execution (program : Program context sources)
    (arguments : Arguments.Runtime.Arguments) : Applications.Execution :=
  let source := program.source
  let entry := argumentFrame (context.main.model context.mainOther) sources
    source.parsed.specification.exports source.parsed.body.info
  let final := declarationsFrame (context.main.model context.mainOther) sources
    source.parsed.specification.exports source.parsed.body.info
  let hasArgument := (contextClauses (context.main.model context.mainOther) sources source.parsed.body.info).argumentsWith
  let input := runtimeInput hasArgument program.fallback arguments
  let valid := runtimeInputValid hasArgument arguments
  let values := source.main.inventory.runtimeValues hasArgument input
  Applications.executeStatements
    (source.main.inventory.environment (buildSummaryLibrary source.package.entries).environment)
    (Packages.initialState source.parsed.body.info.stateSchema) input valid values source.main.code
    (source.main.inventory.runtimeIntegers entry final)
    (source.main.inventory.runtimeBooleans entry values input valid)

/-- Execute original global RHSs in their declaration order before Main.
The public value store seeds Main's original declarations; the simultaneous
private writes supply the persistent frame used by its stateful statements. -/
noncomputable def Program.originalExecution (program : Program context sources)
    (constants : List (OriginalConstant (sources.prefix .packageSpecification)))
    (states : List (OriginalStateInitializer (sources.prefix .packageBody)))
    (arguments : Arguments.Runtime.Arguments) : Applications.Execution :=
  let source := program.source
  let publicValues := evaluateOriginalConstants Bindings.emptyValues [] true OrderedValues.empty constants
  let globals := loadOrderedStates Bindings.emptyValues [] true 1 publicValues
    ⟨Integer.emptyStore, Boolean.emptyStore⟩ states
  let final := declarationsFrame (context.main.model context.mainOther) sources
    source.parsed.specification.exports source.parsed.body.info
  let hasArgument := (contextClauses (context.main.model context.mainOther) sources source.parsed.body.info).argumentsWith
  let input := runtimeInput hasArgument program.fallback arguments
  let valid := runtimeInputValid hasArgument arguments
  let values := source.main.inventory.runtimeValues hasArgument input
  let integers := ArrayBindings.integerStore final.arrayNames.names final.arrayNames.values
    (Integer.executeDeclarations publicValues.integers source.main.inventory.integers).store
  let booleans := executeBooleanDeclarations values input valid Integer.emptyStore source.main.inventory.booleans
    publicValues.booleanStore
  Applications.executeStatements
    (source.main.inventory.environment (buildSummaryLibrary source.package.entries).environment)
    globals input valid values source.main.code integers booleans

def Program.SourceInitialized (program : Program context sources) : Prop :=
  ∃ (constants : List (OriginalConstant (sources.prefix .packageSpecification)))
    (states : List (OriginalStateInitializer (sources.prefix .packageBody))),
    constants.map OriginalConstant.seed = specificationSeeds program.source.package.specRows ∧
    constants.map OriginalConstant.row = specificationObjectRows program.source.package.specRows ∧
    states.map OriginalStateInitializer.row = program.source.parsed.history.objects ∧
    OriginalConstantsFit Bindings.emptyValues [] true OrderedValues.empty constants ∧
    OriginalStatesFit Bindings.emptyValues [] true
      (evaluateOriginalConstants Bindings.emptyValues [] true OrderedValues.empty constants) states ∧
    ∀ arguments, program.originalExecution constants states arguments = program.execution arguments

theorem Program.source_initialized (program : Program context sources)
    (initial : program.source.InitialValues) : program.SourceInitialized := by
  obtain ⟨constants, states, seeds, ordered, fitting, _publicMatch, entryMatch,
    _constantLoad, stateOrder, stateFits, _stateMatch, _extended, loaded⟩ :=
    initial.ordered.execution Bindings.emptyValues [] true
  refine ⟨constants, states, seeds, ordered, stateOrder, fitting, stateFits, ?_⟩
  intro arguments
  have globals := loaded ⟨Integer.emptyStore, Boolean.emptyStore⟩
  change loadOrderedStates Bindings.emptyValues [] true 1
    (evaluateOriginalConstants Bindings.emptyValues [] true OrderedValues.empty constants)
    ⟨Integer.emptyStore, Boolean.emptyStore⟩ states =
      Packages.initialState program.source.parsed.body.info.stateSchema at globals
  simp only [Program.originalExecution, Program.execution, globals, MainInventory.runtimeIntegers,
    MainInventory.runtimeBooleans, entryMatch.1, entryMatch.booleanStore]

theorem Program.body_bounds (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) : program.source.BodyBounds program.source.checks := by
  apply program.source.body_bounds native checked semantic.environment
    (Packages.initialState_fits semantic.schema)
  intro check member
  apply List.mem_append_right
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨check, List.mem_append_left _ member, rfl⟩

/-- Every retained original argument witness supplies the runtime initial
stores directly. No uniqueness or equality of existential fallbacks is assumed. -/
theorem Program.effects_valid (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) (arguments : Arguments.Runtime.Arguments) :
    Sequence.EffectsValid (program.execution arguments).effects := by
  have executed := program.source.parsed.specified ▸
    ApplicationPackageDeclarations.readSpecification_exec context.reader
      (sources.prefix .packageSpecification) {units := sources.units}
  have initial := RuntimeArraySeed.specification_seed executed
  have seed := RuntimeArraySeed.argument_frame (context.main.bodyCalls context.mainOther) sources
    program.source.parsed.specification.exports program.source.parsed.body.info initial
  have states := program.source.main.inventory.runtime_stores
    (program.argument.runtime_start arguments) program.source.main.declarations
    (textOf_valid native.valid) checked.entry seed
  have count := scalar_declarations_count_bound program.source.main.declarations.integers
    checked.entry.native.base.2.2.2.2.2.1.1
  have allowed := states.2.2.1
  rw [← context.main.runtime_initial_flow context.mainOther sources
    program.source.parsed.specification.exports program.source.parsed.body.info count] at allowed
  exact (Applications.statements_execution_sound semantic.environment
    (Packages.initialState_fits semantic.schema) checked.body.form checked.body.check
    states.1 states.2.1 allowed states.2.2.2.1).effects

noncomputable def Program.execute (program : Program context sources)
    (environment : Sequence.Environment) : Output.Runtime.ProcessResult :=
  Sequence.executeEffects environment.output 0 (program.execution environment.arguments).effects

noncomputable def Program.intendedBytes (program : Program context sources)
    (environment : Sequence.Environment) : Source :=
  Sequence.intendedEffectBytes (program.execution environment.arguments).effects

noncomputable def Program.expectedStatus (program : Program context sources)
    (environment : Sequence.Environment) : Nat :=
  Sequence.expectedEffectStatus (program.execution environment.arguments).effects

def Program.SpecifiedOutcome (program : Program context sources) (environment : Sequence.Environment)
    (result : Output.Runtime.ProcessResult) : Prop :=
  Sequence.TraceOutcome environment.output 0 (program.execution environment.arguments).effects result

theorem Program.execution_specified (program : Program context sources) (environment : Sequence.Environment) :
    program.SpecifiedOutcome environment (program.execute environment) :=
  Sequence.effects_execution_specified _ _ _

theorem Program.healthy_execution (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) (environment : Sequence.Environment)
    (healthy : environment.Healthy) :
    program.execute environment = ⟨program.expectedStatus environment, program.intendedBytes environment⟩ :=
  Sequence.healthy_effects _ healthy _ (program.effects_valid native checked semantic environment.arguments)

def BoundedFragment (checks : List Predicate.Check) : Prop :=
  ∀ check ∈ checks, check.InFragment

structure Tools (context : Context) (Artifact : Type) where
  parse : (sources : ApplicationUnits.Bundle) → Program context sources → Nat → Prop
  generate : {sources : ApplicationUnits.Bundle} → Program context sources → List Predicate.Check → Nat → Prop
  prove : List Predicate.Check → Nat → Prop
  verifyFixedLibrary : Nat → Prop
  build : (sources : ApplicationUnits.Bundle) → Program context sources → Artifact → Nat → Prop
  execute : Artifact → Sequence.Environment → Output.Runtime.ProcessResult → Prop

/-- Faithful generation and concrete-fragment completion are the same
external assumptions as the ordinary source boundary. Build consumes the
original Bundle; its program argument identifies the parsed semantics, never
replacement Ada source. Library completion is separate from application proof.
These are explicit hypotheses about trusted tools, not axioms or membership
rules and not an assumption that every accepted program proves. -/
structure ToolContract {Artifact : Type} (tools : Tools context Artifact) : Prop where
  parseCompletes : ∀ sources (program : Program context sources), context.Admitted sources →
    ∃ steps, tools.parse sources program steps
  parseFaithful : ∀ sources (program : Program context sources) steps,
    tools.parse sources program steps → context.Admitted sources
  generationCompletes : ∀ {sources} (program : Program context sources) parseSteps,
    tools.parse sources program parseSteps → ∃ checks steps, tools.generate program checks steps
  generationFaithful : ∀ {sources} (program : Program context sources) checks steps,
    tools.generate program checks steps →
      ∀ check ∈ checks, ∃ schema ∈ program.source.checks, check.Refines schema
  boundedProofCompletes : ∀ checks, BoundedFragment checks → ∃ steps, tools.prove checks steps
  fixedLibraryProofCompletes : ∃ steps, tools.verifyFixedLibrary steps
  buildCompletes : ∀ sources (program : Program context sources) steps, tools.parse sources program steps →
    ∃ artifact buildSteps, tools.build sources program artifact buildSteps
  compilationPreserves : ∀ sources (program : Program context sources) artifact buildSteps,
    tools.build sources program artifact buildSteps →
      ∀ environment result, tools.execute artifact environment result → result = program.execute environment
  compilationRealizes : ∀ sources (program : Program context sources) artifact buildSteps,
    tools.build sources program artifact buildSteps →
      ∀ environment, tools.execute artifact environment (program.execute environment)

/-- A mathematical instance witnesses consistency of the external interface.
It is not an implementation or verification of the native tools. -/
noncomputable def modelTools (context : Context) : Tools context (Sigma (Program context)) where
  parse := fun sources _ steps => context.Admitted sources ∧ steps = 1
  generate := fun program checks steps => checks = program.source.checks ∧ steps = 1
  prove := fun checks steps => BoundedFragment checks ∧ steps = checks.length + 1
  verifyFixedLibrary := fun steps => steps = 1
  build := fun sources program artifact steps => artifact = ⟨sources, program⟩ ∧ steps = 1
  execute := fun artifact environment result => result = artifact.2.execute environment

theorem model_tool_contract (context : Context) : ToolContract (modelTools context) where
  parseCompletes := fun _ _ admitted => ⟨1, admitted, rfl⟩
  parseFaithful := fun _ _ _ parsed => parsed.1
  generationCompletes := fun program _ _ => ⟨program.source.checks, 1, rfl, rfl⟩
  generationFaithful := by
    intro sources program checks steps generated check member
    exact ⟨check, by simpa only [generated.1] using member, Predicate.Check.refines_refl _⟩
  boundedProofCompletes := fun checks fragment => ⟨checks.length + 1, fragment, rfl⟩
  fixedLibraryProofCompletes := ⟨1, rfl⟩
  buildCompletes := fun sources program _ _ => ⟨⟨sources, program⟩, 1, rfl, rfl⟩
  compilationPreserves := by
    intro sources program artifact steps built environment result executed
    simpa only [modelTools, built.1] using executed
  compilationRealizes := by
    intro sources program artifact steps built environment
    simp only [modelTools, built.1]

inductive Pipeline {Artifact : Type} (tools : Tools context Artifact)
    (sources : ApplicationUnits.Bundle) (program : Program context sources) : Artifact → Nat → Prop
  | complete {checks : List Predicate.Check} {artifact : Artifact}
      {parseSteps generateSteps proofSteps librarySteps buildSteps : Nat} :
      tools.parse sources program parseSteps → tools.generate program checks generateSteps →
      tools.prove checks proofSteps → tools.verifyFixedLibrary librarySteps →
      tools.build sources program artifact buildSteps →
      Pipeline tools sources program artifact
        (parseSteps + generateSteps + proofSteps + librarySteps + buildSteps)

theorem generated_fragment {Artifact : Type} {tools : Tools context Artifact}
    (contract : ToolContract tools) (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) {checks : List Predicate.Check} {steps : Nat}
    (generated : tools.generate program checks steps) : BoundedFragment checks := by
  intro check member
  obtain ⟨schema, present, refined⟩ := contract.generationFaithful program checks steps generated check member
  exact Predicate.Check.fragment_of_refines refined
    (program.source.checks_fragment native checked semantic schema present)

theorem automatic_pipeline {Artifact : Type} {tools : Tools context Artifact}
    (contract : ToolContract tools) (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) :
    ∃ artifact steps, Pipeline tools sources program artifact steps := by
  obtain ⟨parseSteps, parsed⟩ := contract.parseCompletes sources program (program.admitted native)
  obtain ⟨checks, generateSteps, generated⟩ := contract.generationCompletes program parseSteps parsed
  obtain ⟨proofSteps, proved⟩ := contract.boundedProofCompletes checks
    (generated_fragment contract program native checked semantic generated)
  obtain ⟨librarySteps, library⟩ := contract.fixedLibraryProofCompletes
  obtain ⟨artifact, buildSteps, built⟩ := contract.buildCompletes sources program parseSteps parsed
  exact ⟨artifact, _, .complete parsed generated proved library built⟩

/-- The same generated checks, proof and original-source build lead to the
specified runtime trace, including external failure; healthy output preserves
the intended bytes and status for every runtime argument list. -/
theorem pipeline_execution {Artifact : Type} {tools : Tools context Artifact}
    (contract : ToolContract tools) (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) {artifact : Artifact} {steps : Nat}
    (pipeline : Pipeline tools sources program artifact steps) :
    ∀ environment,
      tools.execute artifact environment (program.execute environment) ∧
      (∀ result, tools.execute artifact environment result → program.SpecifiedOutcome environment result) ∧
      (environment.Healthy → tools.execute artifact environment
        ⟨program.expectedStatus environment, program.intendedBytes environment⟩) := by
  cases pipeline with
  | complete parsed generated proved library built =>
    intro environment
    have actual := contract.compilationRealizes _ _ _ _ built environment
    refine ⟨actual, ?_, ?_⟩
    · intro result executed
      rw [contract.compilationPreserves _ _ _ _ built environment result executed]
      exact program.execution_specified environment
    · intro healthy
      simpa only [program.healthy_execution native checked semantic environment healthy] using actual

end OriginalTools
end Silver.ApplicationPackageOriginal
