module

public import Silver.ScalarInitializerSingleToolReading
public import Silver.SourceBridge

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single.SourceTools
open Compose OriginalSourceTools

/-- Each generated check refines a schema from the reading of the same
original source. Both directions of compiled execution refer to that reading
for every process environment and output failure. -/
structure Contract {Artifact} (tools : Operations Source Artifact) : Prop where
  parseCompletes : ∀ text, accepts text = true → ∃ steps, tools.parse text steps
  parseFaithful : ∀ text steps, tools.parse text steps → accepts text = true
  generationCompletes : ∀ text parseSteps, tools.parse text parseSteps → ∃ checks steps, tools.generate text checks steps
  generationFaithful : ∀ text (reading : Reading text) checks steps, tools.generate text checks steps →
    ∀ check ∈ checks, ∃ schema ∈ reading.checks, check.Refines schema
  boundedProofCompletes : ∀ checks : List Predicate.Check, (∀ check ∈ checks, check.InFragment) → ∃ steps, tools.prove checks steps
  fixedLibraryProofCompletes : ∃ steps, tools.verifyFixedLibrary steps
  buildCompletes : ∀ text parseSteps, tools.parse text parseSteps → ∃ artifact steps, tools.build text artifact steps
  compilationPreserves : ∀ text (reading : Reading text) artifact steps, tools.build text artifact steps →
    ∀ env result, tools.execute artifact env result → result = reading.observe env
  compilationRealizes : ∀ text (reading : Reading text) artifact steps, tools.build text artifact steps →
    ∀ env, tools.execute artifact env (reading.observe env)

/-- The mathematical artifact is the unchanged single source. Generation
and execution quantify over readings of that very text. -/
noncomputable def modelTools : Operations Source Source where
  parse := fun text steps => accepts text = true ∧ steps = 1
  generate := fun text checks steps => ∃ reading : Reading text, checks = reading.checks ∧ steps = 1
  prove := fun checks steps => (∀ check ∈ checks, check.InFragment) ∧ steps = checks.length + 1
  verifyFixedLibrary := fun steps => steps = 1
  build := fun text artifact steps => artifact = text ∧ accepts text = true ∧ steps = 1
  execute := fun text env result => ∃ reading : Reading text, result = reading.observe env

theorem model_contract : Contract modelTools where
  parseCompletes := fun _ accepted => ⟨1, accepted, rfl⟩
  parseFaithful := fun _ _ parsed => parsed.1
  generationCompletes := by
    intro text _ parsed
    obtain ⟨reading⟩ := read parsed.1
    exact ⟨reading.checks, 1, reading, rfl, rfl⟩
  generationFaithful := by
    intro text reading _ _ generated check present
    obtain ⟨other, rfl, _⟩ := generated
    cases reading.unique other
    exact ⟨check, present, Predicate.Check.refines_refl _⟩
  boundedProofCompletes := fun checks fragment => ⟨_, fragment, rfl⟩
  fixedLibraryProofCompletes := ⟨1, rfl⟩
  buildCompletes := fun text _ parsed => ⟨text, 1, rfl, parsed.1, rfl⟩
  compilationPreserves := by
    intro text reading artifact _ built env result executed
    obtain ⟨rfl, _⟩ := built
    obtain ⟨other, same⟩ := executed
    cases reading.unique other
    exact same
  compilationRealizes := by
    intro text reading artifact _ built env
    obtain ⟨rfl, _⟩ := built
    exact ⟨reading, rfl⟩

variable {Artifact : Type} {tools : Operations Source Artifact} {text : Source}

theorem generated_fragment (contract : Contract tools) (reading : Reading text) {checks steps}
    (generated : tools.generate text checks steps) : ∀ check ∈ checks, check.InFragment := by
  intro check present
  obtain ⟨schema, included, refines⟩ := contract.generationFaithful text reading checks steps generated check present
  exact Predicate.Check.fragment_of_refines refines (reading.fragment schema included)

abbrev Pipeline (tools : Operations Source Artifact) (text : Source) :=
  OriginalSourceTools.Pipeline tools text (!Silver.accepts text)

theorem automatic_pipeline (contract : Contract tools) (reading : Reading text) : ∃ artifact steps, Pipeline tools text artifact steps := by
  obtain ⟨parseSteps, parsed⟩ := contract.parseCompletes text reading.accepted
  obtain ⟨checks, genSteps, generated⟩ := contract.generationCompletes text parseSteps parsed
  obtain ⟨proofSteps, proved⟩ := contract.boundedProofCompletes checks (generated_fragment contract reading generated)
  obtain ⟨artifact, buildSteps, built⟩ := contract.buildCompletes text parseSteps parsed
  have library : ∃ steps, tools.libraryEvidence (!Silver.accepts text) steps := by
    cases kind : Silver.accepts text with
    | true => exact ⟨0, rfl⟩
    | false => exact contract.fixedLibraryProofCompletes
  obtain ⟨steps, verified⟩ := library
  exact ⟨artifact, _, .complete parsed generated proved verified built⟩

theorem pipeline_execution (contract : Contract tools) (reading : Reading text) {artifact steps}
    (pipeline : Pipeline tools text artifact steps) : ∀ env,
      tools.execute artifact env (reading.observe env) ∧
      (∀ result, tools.execute artifact env result → result = reading.observe env ∧
        Sequence.TraceOutcome env.output 0 (reading.effects env.arguments) result) ∧
      (env.Healthy → tools.execute artifact env
        ⟨Sequence.expectedEffectStatus (reading.effects env.arguments), Sequence.intendedEffectBytes (reading.effects env.arguments)⟩) := by
  cases pipeline with
  | complete _ _ _ _ built =>
    intro env
    have realizes := contract.compilationRealizes text reading artifact _ built env
    refine ⟨realizes, ?_, ?_⟩
    · intro result executed
      have same := contract.compilationPreserves text reading artifact _ built env result executed
      exact ⟨same, same.symm ▸ reading.specified env⟩
    · intro ok
      simpa only [reading.healthy env ok] using realizes

/-- The null and output selectors use their checked source files. Null Main
has no effects. For an output Main, the same public result selects declarations,
checks and executable statements independently of arguments and output devices. -/
theorem actual_single_file_tools (contract : Contract tools) :
    Silver.SourceBridge.CheckedSource ∧ Checked Silver.Source.outputBodyTokens ∧ SpecChecked Silver.Source.outputSpecTokens ∧
    MetadataChecked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens ∧
    Contract modelTools ∧ ∀ text, accepts text = true →
      ∃ (reading : Reading text) (artifact : Artifact) (steps : Nat), reading.SourceAssurance ∧ Pipeline tools text artifact steps ∧
        ∀ env, tools.execute artifact env (reading.observe env) ∧
          (∀ result, tools.execute artifact env result → result = reading.observe env ∧
            Sequence.TraceOutcome env.output 0 (reading.effects env.arguments) result) ∧
          (env.Healthy → tools.execute artifact env
            ⟨Sequence.expectedEffectStatus (reading.effects env.arguments), Sequence.intendedEffectBytes (reading.effects env.arguments)⟩) := by
  refine ⟨Silver.SourceBridge.checked_source, actual_checked, actual_spec_checked, actual_metadata_checked, model_contract, ?_⟩
  intro text accepted
  obtain ⟨reading⟩ := read accepted
  obtain ⟨artifact, steps, pipeline⟩ := automatic_pipeline contract reading
  exact ⟨reading, artifact, steps, reading.sourceAssurance, pipeline, pipeline_execution contract reading pipeline⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single.SourceTools
