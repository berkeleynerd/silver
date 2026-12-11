module

public import Silver.ScalarInitializerCurrentToolAgreement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Predicate Occurrence.Mixed ExpressionFunctions
open Silver.ApplicationPackageOriginal.OriginalTools (Tools Pipeline BoundedFragment)

/-- The original package, local routine and Main scans determine their
blocks at every reached cursor, including the masks carried by each scan. -/
theorem readings_agree (context : Context) : ReadingsAgree context :=
  readings_agree_of_bodies context (fun _ _ => PackageNative.body_agreement _)
    (fun _ _ => Ordinary.localBodyAgreement _) (fun _ _ => mainBlockAgreement _)

theorem model_tool_contract (context : Context) : ToolContract context (modelTools context) :=
  model_tool_contract_of_agreement context (readings_agree context)

/-- Discharge and execution for the same original bundle. Every independent
reading supplies the same ordered checks and the same observable reply for
every argument list, including externally failing output environments. -/
structure Execution {context : Context} {sources : ApplicationUnits.Bundle}
    {Artifact : Type} (tools : Tools Artifact) (reading : Reading context sources)
    (artifact : Artifact) (steps : Nat) : Prop where
  fragment : BoundedFragment reading.checks
  discharged : Semantics.discharge (reading.checks.map Predicate.Check.toObligation) = true
  dischargeSteps : ∃ n, n ≤ reading.checks.length + 1 ∧
    Semantics.DischargeSteps (reading.checks.map Predicate.Check.toObligation) true n
  pipeline : Pipeline tools sources artifact steps
  events : ∀ original : Reading context sources, ∀ raw,
    (reading.original.runtime raw).effects = (original.original.runtime raw).effects
  invalidArguments : (context.answer sources reading.represented).usesArguments = true →
    ∀ environment : Sequence.Environment,
      Arguments.Runtime.inputIsValid environment.arguments = false →
      let effects := (reading.original.runtime environment.arguments).effects
      Sequence.Effect.reject ∈ effects ∧ Predicate.NoOutput effects ∧
        reading.observe environment = ⟨1, []⟩
  readings : ∀ original : Reading context sources,
    reading.checks = original.checks ∧
    (∀ checks n, tools.generate sources checks n →
      ∀ check ∈ checks, ∃ schema ∈ original.checks, check.Refines schema) ∧
    ∀ environment,
      reading.observe environment = original.observe environment ∧
      tools.execute artifact environment (original.observe environment) ∧
      (∀ result, tools.execute artifact environment result → result = original.observe environment ∧
        Sequence.TraceOutcome environment.output 0 (original.original.runtime environment.arguments).effects result) ∧
      (environment.Healthy → tools.execute artifact environment
        ⟨Sequence.expectedEffectStatus (original.original.runtime environment.arguments).effects,
         Sequence.intendedEffectBytes (original.original.runtime environment.arguments).effects⟩)

theorem admitted_execution {context : Context} {sources : ApplicationUnits.Bundle} {Artifact : Type}
    {tools : Tools Artifact} (contract : ToolContract context tools) (admitted : context.Admitted sources) :
    ∃ reading : Reading context sources, ∃ artifact steps, Execution tools reading artifact steps := by
  obtain ⟨reading⟩ := context.reading admitted
  obtain ⟨artifact, steps, ran⟩ := automatic_pipeline contract reading
  obtain ⟨discharged, terminates⟩ := reading.original.discharge
  have agreement (original : Reading context sources) :=
    Reading.observations_of_bodies (PackageNative.body_agreement _) (Ordinary.localBodyAgreement _)
      (mainBlockAgreement _) reading original
  refine ⟨reading, artifact, steps, reading.fragment, discharged, terminates, ran,
    fun original => (agreement original).2.1, reading.original.invalid_observation, ?_⟩
  intro original
  obtain ⟨checks, _, behavior⟩ := agreement original
  exact ⟨checks, contract.generationFaithful sources original, fun environment =>
    ⟨behavior environment, pipeline_execution contract original ran environment⟩⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
