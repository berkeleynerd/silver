module

public import Silver.ScalarInitializerApplicationReading
public import Silver.ProtectedCurrentProgram
public import Silver.ProtectedPackageInitialValues
public import Silver.ApplicationToolInterfaces

@[expose] public section
noncomputable section

/-! Relational external-tool contracts for the current package/Main reader.
Every reading carries the original, argument-independent declaration and body
inventory. No arbitrary reading is chosen by the contract. The model theorem
below explicitly needs source-reading agreement; its concrete discharge is a
separate source-correspondence obligation, not an external-tool assumption. -/
namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open ApplicationAdmission
open Silver.ApplicationPackageOriginal.OriginalTools (Tools Pipeline BoundedFragment)

structure Context where
  imports : Imports
  physical : Occurrence.Mixed.ConditionNative.Reached.PhysicalLibrary
  booleans : BooleanElaboration.Native.SourceImports.Current.Library
  tokens : List String
  checked : BooleanElaboration.Native.SourceChecks.Checked tokens
  ambient : ApplicationNative.Locals
  unitAmbient : ApplicationNative.Locals
  mainAmbient : ApplicationNative.Locals

def Context.locals (context : Context) (sources : ApplicationUnits.Bundle) : ApplicationNative.Locals :=
  context.ambient.set .bundle "sources" sources

/-- All callbacks use the Current package and full Main readers. The native
unit and Main scratch stores are retained independently of the outer locals. -/
noncomputable def Context.callbacks (context : Context) (sources : ApplicationUnits.Bundle)
    (represented : sources.Representable) : ApplicationAdmission.Calls where
  allowedSource := context.imports.allowedSource
  chargeUnit := context.imports.chargeUnit
  stateValid := ApplicationPackageFrames.stateValid
  packageSpecification := Packages.ProtectedObjects.Specification.readPackage context.booleans.condition
  packageBody := Packages.ProtectedObjects.PackageReaders.readUnit (.packed sources .packageBody)
    (bodyLength represented) context.booleans.condition context.imports.cells context.imports.ordinary context.unitAmbient
  packageMain := Current.physicalMain context.physical context.imports.main context.mainAmbient

noncomputable def Context.answer (context : Context) (sources : ApplicationUnits.Bundle)
    (represented : sources.Representable) : AnalysisResult :=
  ApplicationAdmission.Native.analyzeBody.eval
    (ApplicationAdmission.Native.modelCallees (context.callbacks sources represented))
    (context.locals sources)

def Context.Admitted (context : Context) (sources : ApplicationUnits.Bundle) : Prop :=
  ∃ represented : sources.Representable, (context.answer sources represented).accepted = true

attribute [local irreducible] Native.analyzeBody
  Packages.ProtectedObjects.PackageReaders.readUnit Current.physicalMain

private theorem Context.callbacks_full (context : Context) (sources : ApplicationUnits.Bundle)
    (represented : sources.Representable) :
    Current.fullCalls context.physical context.booleans.condition sources represented context.imports.cells
      context.imports.ordinary context.unitAmbient context.mainAmbient (context.callbacks sources represented)
      context.imports.main = context.callbacks sources represented := by
  unfold Current.fullCalls Current.packageReaders Context.callbacks
  rfl

structure Reading (context : Context) (sources : ApplicationUnits.Bundle) where
  represented : sources.Representable
  accepted : (context.answer sources represented).accepted = true
  valid : sources.Valid
  program : Current.ParsedPackage context.booleans.condition (.packed sources .packageBody)
    (bodyLength represented) context.imports.cells context.imports.ordinary context.unitAmbient
    (context.callbacks sources represented) sources (context.answer sources represented)
  original : Current.MainReading context.physical program context.imports.main context.mainAmbient
  initialization : ∀ strings input valid, original.inventory.InitialValues strings input valid

theorem Context.reading (context : Context) {sources : ApplicationUnits.Bundle} (admitted : context.Admitted sources) :
    Nonempty (Reading context sources) := by
  obtain ⟨represented, accepted⟩ := admitted
  have ran := Current.native_reading context.physical context.booleans.condition context.imports.cells
    context.imports.ordinary context.unitAmbient context.mainAmbient (context.callbacks sources represented)
    context.imports.main (context.locals sources) represented
  dsimp only at ran
  simp only [Context.locals, ApplicationNative.Locals.set_get_same] at ran
  change (context.answer sources represented).accepted = true →
    ∃ program : Current.ParsedPackage context.booleans.condition (.packed sources .packageBody)
      (bodyLength represented) context.imports.cells context.imports.ordinary context.unitAmbient
      (context.callbacks sources represented) sources (context.answer sources represented),
      Nonempty (Current.MainReading context.physical program context.imports.main context.mainAmbient) at ran
  obtain ⟨program, ⟨original⟩⟩ := ran accepted
  have acceptedModel := accepted
  rw [Context.answer, Native.analyzeBody_meaning] at acceptedModel
  have valid : sources.Valid := ⟨represented, (analyzeApplication_trace acceptedModel).layout⟩
  have values (strings : Bindings.Values) (input : Source) (flag : Bool) :=
    original.initial_values context.booleans.checkedReaders context.checked valid strings input flag
  exact ⟨⟨represented, accepted, valid, program, original, fun strings input flag =>
    Classical.choice (values strings input flag)⟩⟩

namespace Reading
variable {context : Context} {sources : ApplicationUnits.Bundle}

theorem admitted (reading : Reading context sources) : context.Admitted sources :=
  ⟨reading.represented, reading.accepted⟩

noncomputable def checks (reading : Reading context sources) : List Predicate.Check :=
  (reading.initialization Bindings.emptyValues [] true).specificationValues.componentChecks ++ reading.original.checks
noncomputable def observe (reading : Reading context sources) : Sequence.Environment → Output.Runtime.ProcessResult :=
  reading.original.observe

theorem fragment (reading : Reading context sources) : BoundedFragment reading.checks :=
  reading.original.initializer_checks (reading.initialization Bindings.emptyValues [] true)

theorem discharge (reading : Reading context sources) :
    Semantics.discharge (reading.checks.map Predicate.Check.toObligation) = true ∧
      ∃ steps, steps ≤ reading.checks.length + 1 ∧
        Semantics.DischargeSteps (reading.checks.map Predicate.Check.toObligation) true steps :=
  reading.original.initializer_discharge (reading.initialization Bindings.emptyValues [] true)

theorem specified (reading : Reading context sources) (environment : Sequence.Environment) :
    Sequence.TraceOutcome environment.output 0 (reading.original.runtime environment.arguments).effects
      (reading.observe environment) := reading.original.specified environment

theorem healthy (reading : Reading context sources) (environment : Sequence.Environment) (ok : environment.Healthy) :
    reading.observe environment =
      ⟨Sequence.expectedEffectStatus (reading.original.runtime environment.arguments).effects,
       Sequence.intendedEffectBytes (reading.original.runtime environment.arguments).effects⟩ := reading.original.healthy ok

end Reading

/-- This property must be proved from the anchored native source readers.
It is deliberately separate from the trusted external-tool contract. -/
def ReadingsAgree (context : Context) : Prop :=
  ∀ sources (one two : Reading context sources),
    one.checks = two.checks ∧ ∀ environment, one.observe environment = two.observe environment

structure ToolContract (context : Context) {Artifact : Type} (tools : Tools Artifact) : Prop where
  parseCompletes : ∀ sources, context.Admitted sources → ∃ steps, tools.parse sources steps
  parseFaithful : ∀ sources steps, tools.parse sources steps → context.Admitted sources
  generationCompletes : ∀ sources parseSteps, tools.parse sources parseSteps →
    ∃ checks steps, tools.generate sources checks steps
  generationFaithful : ∀ sources (reading : Reading context sources) checks steps,
    tools.generate sources checks steps →
      ∀ check ∈ checks, ∃ schema ∈ reading.checks, check.Refines schema
  boundedProofCompletes : ∀ checks, BoundedFragment checks → ∃ steps, tools.prove checks steps
  fixedLibraryProofCompletes : ∃ steps, tools.verifyFixedLibrary steps
  buildCompletes : ∀ sources steps, tools.parse sources steps → ∃ artifact buildSteps, tools.build sources artifact buildSteps
  compilationPreserves : ∀ sources (reading : Reading context sources) artifact buildSteps,
    tools.build sources artifact buildSteps →
      ∀ environment result, tools.execute artifact environment result → result = reading.observe environment
  compilationRealizes : ∀ sources (reading : Reading context sources) artifact buildSteps,
    tools.build sources artifact buildSteps →
      ∀ environment, tools.execute artifact environment (reading.observe environment)

/-- The mathematical artifact is the original Bundle. Generation and execution
are relations over actual current readings of that Bundle. -/
noncomputable def modelTools (context : Context) : Tools ApplicationUnits.Bundle where
  parse := fun sources steps => context.Admitted sources ∧ steps = 1
  generate := fun sources checks steps => ∃ reading : Reading context sources, checks = reading.checks ∧ steps = 1
  prove := fun checks steps => BoundedFragment checks ∧ steps = checks.length + 1
  verifyFixedLibrary := fun steps => steps = 1
  build := fun sources artifact steps => artifact = sources ∧ steps = 1
  execute := fun sources environment result => ∃ reading : Reading context sources, result = reading.observe environment

theorem model_tool_contract_of_agreement (context : Context) (agree : ReadingsAgree context) :
    ToolContract context (modelTools context) where
  parseCompletes := fun _ admitted => ⟨1, admitted, rfl⟩
  parseFaithful := fun _ _ parsed => parsed.1
  generationCompletes := by
    intro sources steps parsed
    obtain ⟨reading⟩ := context.reading parsed.1
    exact ⟨reading.checks, 1, reading, rfl, rfl⟩
  generationFaithful := by
    intro sources reading checks steps generated check member
    obtain ⟨other, rfl, _⟩ := generated
    rw [(agree sources other reading).1] at member
    exact ⟨check, member, Predicate.Check.refines_refl _⟩
  boundedProofCompletes := fun checks fragment => ⟨checks.length + 1, fragment, rfl⟩
  fixedLibraryProofCompletes := ⟨1, rfl⟩
  buildCompletes := fun sources _ _ => ⟨sources, 1, rfl, rfl⟩
  compilationPreserves := by
    intro sources reading artifact steps built environment result executed
    obtain ⟨rfl, _⟩ := built
    obtain ⟨other, same⟩ := executed
    exact same.trans ((agree _ other reading).2 environment)
  compilationRealizes := by
    intro sources reading artifact steps built environment
    obtain ⟨rfl, _⟩ := built
    exact ⟨reading, rfl⟩

variable {context : Context} {Artifact : Type} {tools : Tools Artifact} {sources : ApplicationUnits.Bundle}

theorem generated_fragment (contract : ToolContract context tools) (reading : Reading context sources)
    {checks : List Predicate.Check} {steps : Nat} (generated : tools.generate sources checks steps) :
    BoundedFragment checks := by
  intro check member
  obtain ⟨schema, present, refined⟩ := contract.generationFaithful sources reading checks steps generated check member
  exact Predicate.Check.fragment_of_refines refined (reading.fragment schema present)

theorem automatic_pipeline (contract : ToolContract context tools) (reading : Reading context sources) :
    ∃ artifact steps, Pipeline tools sources artifact steps := by
  obtain ⟨parseSteps, parsed⟩ := contract.parseCompletes sources reading.admitted
  obtain ⟨checks, generateSteps, generated⟩ := contract.generationCompletes sources parseSteps parsed
  obtain ⟨proofSteps, proved⟩ := contract.boundedProofCompletes checks (generated_fragment contract reading generated)
  obtain ⟨librarySteps, library⟩ := contract.fixedLibraryProofCompletes
  obtain ⟨artifact, buildSteps, built⟩ := contract.buildCompletes sources parseSteps parsed
  exact ⟨artifact, _, .complete parsed generated proved library built⟩

theorem pipeline_execution (contract : ToolContract context tools) (reading : Reading context sources)
    {artifact : Artifact} {steps : Nat} (pipeline : Pipeline tools sources artifact steps) :
    ∀ environment,
      tools.execute artifact environment (reading.observe environment) ∧
      (∀ result, tools.execute artifact environment result → result = reading.observe environment ∧
        Sequence.TraceOutcome environment.output 0 (reading.original.runtime environment.arguments).effects result) ∧
      (environment.Healthy → tools.execute artifact environment
        ⟨Sequence.expectedEffectStatus (reading.original.runtime environment.arguments).effects,
         Sequence.intendedEffectBytes (reading.original.runtime environment.arguments).effects⟩) := by
  cases pipeline with
  | complete _ _ _ _ built =>
    intro environment
    have realizes := contract.compilationRealizes sources reading artifact _ built environment
    refine ⟨realizes, ?_, ?_⟩
    · intro result executed
      have same := contract.compilationPreserves sources reading artifact _ built environment result executed
      exact ⟨same, same.symm ▸ reading.specified environment⟩
    · intro healthy
      simpa only [reading.healthy environment healthy] using realizes

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
