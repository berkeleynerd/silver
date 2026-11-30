module

public import Silver.ApplicationPackageOriginalAssurance
public import Silver.ApplicationPackageOriginalSelection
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

theorem Program.effects_valid (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) (arguments : Arguments.Runtime.Arguments) :
    Sequence.EffectsValid (program.execution arguments).effects :=
  (program.source.runtime_sound_at native checked semantic program.argument arguments).effects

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

/-- Every original reading supplies the same ordered checks and the same
process result on every output environment and runtime argument list. -/
theorem Program.observations (left right : Program context sources) :
    left.source.checks = right.source.checks ∧
      ∀ environment, left.execute environment = right.execute environment := by
  cases left.unique right
  exact ⟨rfl, fun _ => rfl⟩

theorem Program.Selected.observations {left right : Program context sources}
    (_first : left.Selected) (_second : right.Selected) :
    left.source.checks = right.source.checks ∧
      ∀ environment, left.execute environment = right.execute environment :=
  left.observations right

structure Tools (Artifact : Type) where
  parse : ApplicationUnits.Bundle → Nat → Prop
  generate : ApplicationUnits.Bundle → List Predicate.Check → Nat → Prop
  prove : List Predicate.Check → Nat → Prop
  verifyFixedLibrary : Nat → Prop
  build : ApplicationUnits.Bundle → Artifact → Nat → Prop
  execute : Artifact → Sequence.Environment → Output.Runtime.ProcessResult → Prop

/-- Generation and build consume the original Bundle. Their semantic
contracts refer to the reading constructed from its native unit histories.
Physical generation coverage, bounded solver completion and faithful
compilation retain their documented external interpretations. -/
structure ToolContract (context : Context) {Artifact : Type} (tools : Tools Artifact) : Prop where
  parseCompletes : ∀ sources, context.Admitted sources → ∃ steps, tools.parse sources steps
  parseFaithful : ∀ sources steps, tools.parse sources steps → context.Admitted sources
  generationCompletes : ∀ sources parseSteps, tools.parse sources parseSteps →
    ∃ checks steps, tools.generate sources checks steps
  generationFaithful : ∀ sources (admitted : context.Admitted sources) checks steps,
    tools.generate sources checks steps →
      ∀ check ∈ checks, ∃ schema ∈ (context.read sources admitted).program.source.checks, check.Refines schema
  boundedProofCompletes : ∀ checks, BoundedFragment checks → ∃ steps, tools.prove checks steps
  fixedLibraryProofCompletes : ∃ steps, tools.verifyFixedLibrary steps
  buildCompletes : ∀ sources steps, tools.parse sources steps →
    ∃ artifact buildSteps, tools.build sources artifact buildSteps
  compilationPreserves : ∀ sources (admitted : context.Admitted sources) artifact buildSteps,
    tools.build sources artifact buildSteps →
      ∀ environment result, tools.execute artifact environment result →
        result = (context.read sources admitted).program.execute environment
  compilationRealizes : ∀ sources (admitted : context.Admitted sources) artifact buildSteps,
    tools.build sources artifact buildSteps →
      ∀ environment, tools.execute artifact environment ((context.read sources admitted).program.execute environment)

/-- Transport the generator's existing contract to independently read
source syntax, preserving ordered source schemas and emitted refinement. -/
theorem ToolContract.generation_for {Artifact : Type} {tools : Tools Artifact}
    (contract : ToolContract context tools) (program : Program context sources) (admitted : context.Admitted sources)
    {checks : List Predicate.Check} {steps : Nat} (generated : tools.generate sources checks steps) :
    ∀ check ∈ checks, ∃ schema ∈ program.source.checks, check.Refines schema := by
  have ordered := ((context.read sources admitted).program.observations program).1
  rw [← ordered]
  exact contract.generationFaithful sources admitted checks steps generated

/-- Every artifact built from this Bundle realizes, and can only return,
the process result of any independent reading of the original source. -/
theorem ToolContract.execution_for {Artifact : Type} {tools : Tools Artifact}
    (contract : ToolContract context tools) (program : Program context sources) (admitted : context.Admitted sources)
    {artifact : Artifact} {steps : Nat} (built : tools.build sources artifact steps) (environment : Sequence.Environment) :
    tools.execute artifact environment (program.execute environment) ∧
      ∀ result, tools.execute artifact environment result → result = program.execute environment := by
  have same := ((context.read sources admitted).program.observations program).2 environment
  constructor
  · rw [← same]
    exact contract.compilationRealizes sources admitted artifact steps built environment
  · intro result executed
    exact (contract.compilationPreserves sources admitted artifact steps built environment result executed).trans same

/-- The mathematical builder returns the Bundle. Both its generated
inventory and the artifact's process result are determined by the same
source reading, independently of the caller's proof of admission. -/
noncomputable def modelTools (context : Context) : Tools ApplicationUnits.Bundle where
  parse := fun sources steps => context.Admitted sources ∧ steps = 1
  generate := fun sources checks steps => ∃ admitted : context.Admitted sources,
    checks = (context.read sources admitted).program.source.checks ∧ steps = 1
  prove := fun checks steps => BoundedFragment checks ∧ steps = checks.length + 1
  verifyFixedLibrary := fun steps => steps = 1
  build := fun sources artifact steps => artifact = sources ∧ steps = 1
  execute := fun artifact environment result => ∃ admitted : context.Admitted artifact,
    result = (context.read artifact admitted).program.execute environment

theorem model_tool_contract (context : Context) : ToolContract context (modelTools context) where
  parseCompletes := fun _ admitted => ⟨1, admitted, rfl⟩
  parseFaithful := fun _ _ parsed => parsed.1
  generationCompletes := fun sources _ parsed =>
    ⟨(context.read sources parsed.1).program.source.checks, 1, parsed.1, rfl, rfl⟩
  generationFaithful := by
    intro sources admitted checks steps generated check member
    obtain ⟨_, rfl, _⟩ := generated
    exact ⟨check, member, Predicate.Check.refines_refl _⟩
  boundedProofCompletes := fun checks fragment => ⟨checks.length + 1, fragment, rfl⟩
  fixedLibraryProofCompletes := ⟨1, rfl⟩
  buildCompletes := fun sources _ _ => ⟨sources, 1, rfl, rfl⟩
  compilationPreserves := by
    intro sources admitted artifact steps built environment result executed
    obtain ⟨rfl, _⟩ := built
    obtain ⟨_, meaning⟩ := executed
    exact meaning
  compilationRealizes := by
    intro sources admitted artifact steps built environment
    obtain ⟨rfl, _⟩ := built
    exact ⟨admitted, rfl⟩

inductive Pipeline {Artifact : Type} (tools : Tools Artifact)
    (sources : ApplicationUnits.Bundle) : Artifact → Nat → Prop
  | complete {checks : List Predicate.Check} {artifact : Artifact}
      {parseSteps generateSteps proofSteps librarySteps buildSteps : Nat} :
      tools.parse sources parseSteps → tools.generate sources checks generateSteps →
      tools.prove checks proofSteps → tools.verifyFixedLibrary librarySteps →
      tools.build sources artifact buildSteps →
      Pipeline tools sources artifact
        (parseSteps + generateSteps + proofSteps + librarySteps + buildSteps)

theorem generated_fragment {Artifact : Type} {tools : Tools Artifact}
    (contract : ToolContract context tools) (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) {checks : List Predicate.Check} {steps : Nat}
    (generated : tools.generate sources checks steps) : BoundedFragment checks := by
  intro check member
  obtain ⟨schema, present, refined⟩ :=
    contract.generation_for program (program.admitted native) generated check member
  exact Predicate.Check.fragment_of_refines refined
    (program.source.checks_fragment native checked semantic schema present)

theorem automatic_pipeline {Artifact : Type} {tools : Tools Artifact}
    (contract : ToolContract context tools) (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) :
    ∃ artifact steps, Pipeline tools sources artifact steps := by
  obtain ⟨parseSteps, parsed⟩ := contract.parseCompletes sources (program.admitted native)
  obtain ⟨checks, generateSteps, generated⟩ := contract.generationCompletes sources parseSteps parsed
  obtain ⟨proofSteps, proved⟩ := contract.boundedProofCompletes checks
    (generated_fragment contract program native checked semantic generated)
  obtain ⟨librarySteps, library⟩ := contract.fixedLibraryProofCompletes
  obtain ⟨artifact, buildSteps, built⟩ := contract.buildCompletes sources parseSteps parsed
  exact ⟨artifact, _, .complete parsed generated proved library built⟩

theorem pipeline_execution {Artifact : Type} {tools : Tools Artifact}
    (contract : ToolContract context tools) (program : Program context sources)
    (native : program.source.NativeFacts) (checked : program.source.Checked)
    (semantic : program.source.Semantic) {artifact : Artifact} {steps : Nat}
    (pipeline : Pipeline tools sources artifact steps) :
    ∀ environment,
      tools.execute artifact environment (program.execute environment) ∧
      (∀ result, tools.execute artifact environment result →
        result = program.execute environment ∧ program.SpecifiedOutcome environment result) ∧
      (environment.Healthy → tools.execute artifact environment
        ⟨program.expectedStatus environment, program.intendedBytes environment⟩) := by
  cases pipeline with
  | complete parsed generated proved library built =>
    intro environment
    obtain ⟨actual, preserves⟩ := contract.execution_for program (program.admitted native) built environment
    refine ⟨actual, ?_, ?_⟩
    · intro result executed
      have outcome := preserves result executed
      refine ⟨outcome, ?_⟩
      rw [outcome]
      exact program.execution_specified environment
    · intro healthy
      simpa only [program.healthy_execution native checked semantic environment healthy] using actual

end OriginalTools
end Silver.ApplicationPackageOriginal
