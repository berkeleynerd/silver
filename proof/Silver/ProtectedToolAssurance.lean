module

public import Silver.ProtectedToolDriver
public import Silver.ProtectedToolModel
public import Silver.ProtectedToolReceipt

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Predicate
variable {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Driver.Host}
  {Artifact : Type} {tools : Tools Artifact}

namespace Driver

/-- Both the project and both command expressions are evaluated from the
trees used to reconstruct Compile. Source files are original slices of the
same bundle including their actual line endings and unmodified comments. -/
structure Prepared (host : Host) (reading : Reading ctx sources) (unit : Job) : Prop where
  driver : Source.driver = String.ofList driverSource
  metadata : Source.applicationReportMetadata = String.ofList metadataSource
  assessment : Source.assessment = String.ofList receiptSource
  same : unit = job host reading
  files : unit.sources = sources ∧
    unit.specification.2 = sources.unitSource .packageSpecification ∧
    unit.body.2 = sources.unitSource .packageBody ∧
    unit.main = ("main.adb", sources.unitSource .mainBody) ∧ unit.libraries = runtime
  selected : mode unit.analysis = true ↔ Declared reading
  names : mode unit.analysis = true →
    PackageBindings.validName (text sources) reading.metadata.protectedObject = true ∧
    PackageBindings.inUnit reading.metadata.protectedObject (sources.units .packageSpecification) = true ∧
    PackageBindings.hasMainDeclaration (text sources) reading.metadata = true
  configured : unit.configuration = some ("ravenscar.adc", configurationText) ↔ Declared reading
  commands :
    let locals := Locals.mk host (packageName sources reading.metadata) (mode unit.analysis)
    unit.project = ("program.gpr", (projectSources.eval locals ++ naming.eval locals) ++
      ((if locals.selected then globalPragmas else "") ++ compiler.eval locals)) ∧
    unit.prove = proofCommand.eval locals ∧ unit.build = buildCommand.eval locals
  compared : ∀ op,
    (Declared reading → packageFiles unit op =
      [.author op unit.specification, .author op unit.body, .configuration op ("ravenscar.adc", configurationText)]) ∧
    (¬Declared reading → packageFiles unit op = [.author op unit.specification, .author op unit.body])

theorem prepared (host : Host) (reading : Reading ctx sources) : Prepared host reading (job host reading) :=
  ⟨driver_exact, metadata_exact, receipt_exact, rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, selected_iff reading,
    selected_owner reading, configuration_iff host reading,
    ⟨congrArg (Prod.mk "program.gpr") (gpr_exact ⟨host, packageName sources reading.metadata, mode
      (job host reading).analysis⟩), rfl, rfl⟩,
    fun op => ⟨fun declared => protected_files host reading declared op,
      fun ordinary => ordinary_files host reading ordinary op⟩⟩

end Driver

open Packages.ProtectedObjects.Locking

/-- The single package ordinal strictly decreases at each nested call.
Sequential calls may return and visit the same operation again. -/
def remaining (info : PackageBindings.Metadata) : Caller → Nat
  | .main => info.completed
  | .routine id => id - 1

theorem bounded_path (reading : Reading ctx sources) {caller stack}
    (path : Path reading.metadata caller stack) : stack.length ≤ remaining reading.metadata caller := by
  induction path with
  | stop => exact Nat.zero_le _
  | @call caller id rest edge _ bound =>
    obtain ⟨positive, active, _, earlier⟩ := direct_invariant reading.metadata_complete edge
    simp only [List.length_cons]
    change rest.length ≤ id - 1 at bound
    cases caller with
    | main => change _ ≤ reading.metadata.completed; omega
    | routine owner =>
      have decreases := earlier owner rfl
      change _ ≤ owner - 1
      omega

/-- This is independent of report pruning. Each source occurrence has an
automatic proof even when it is eliminated, and every surviving check and
every action, flow, call and acquisition duty has a semantic interpretation
on the original, complete reader. -/
structure Execution (host : Driver.Host) (tools : Tools Artifact) (reading : Reading ctx sources)
    (artifact : Artifact) (steps : Nat) : Prop where
  prepared : Driver.Prepared host reading (Driver.job host reading)
  source : Finished (inventory sources reading.metadata reading.checks (duties reading.metadata))
  scalar : ∀ check ∈ reading.checks, check.Valid
  required : ∀ d, Required reading.metadata d → d ∈ duties reading.metadata ∧ d.Valid reading
  depth : ∀ caller stack, Path reading.metadata caller stack → stack.length ≤ remaining reading.metadata caller
  generated : ∃ output, Run tools (Driver.job host reading) output artifact steps ∧
    Coverage tools (Driver.job host reading) reading.checks output ∧
    (∀ check ∈ output.checks, check.Valid) ∧
    (∀ d, d ∈ output.extra ↔ Required reading.metadata d) ∧
    ∀ d ∈ output.extra, d.Valid reading
  projected : CurrentTools.CheckedExecution (tools.project (Driver.job host reading)) reading artifact steps

theorem automatic_pipeline (contract : Contract ctx host tools) (reading : Reading ctx sources) :
    ∃ artifact steps, Execution host tools reading artifact steps := by
  let unit := Driver.job host reading
  obtain ⟨p, parsed⟩ := contract.parseCompletes reading
  obtain ⟨output, g, generated⟩ := contract.generationCompletes unit p parsed
  have cover := contract.generationFaithful reading output g generated
  have bounded := checked reading cover
  obtain ⟨v, proved⟩ := contract.boundedProofCompletes unit output g generated bounded
  obtain ⟨l, library⟩ := contract.fixedLibraryProofCompletes unit p parsed
  obtain ⟨artifact, b, built⟩ := contract.buildCompletes unit p parsed
  have ran : Run tools unit output artifact (p + g + v + l + b) :=
    ⟨bounded, p, g, v, l, b, parsed, generated, proved, library, built, rfl⟩
  obtain ⟨finished, scalar, required⟩ := complete reading
  exact ⟨artifact, _, Driver.prepared host reading, finished, scalar, required,
    fun _ _ => bounded_path reading, ⟨output, ran, cover, fun _ member => Check.fragment_valid (bounded.scalar _ member),
      fun d => (cover.structural d).trans duties_exact, fun d member => semantic reading (bounded.structural d member)⟩,
    ran.project contract reading⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
