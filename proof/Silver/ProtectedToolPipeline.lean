module

public import Silver.ProtectedToolSafety
public import Silver.ProtectedToolRoute

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Silver.ApplicationPackageOriginal.OriginalTools (BoundedFragment)
open Predicate

/-- Occurrences carry zero-based positions in the entire ordered inventory,
including initializer and action groups. Equal schemas in different bodies
or arms therefore have different source positions. The structural list is
the workload before any reporting or aggregation of proof messages. -/
structure Generated where
  scalar : List (Check × Nat)
  extra : List Duty

def Generated.checks (output : Generated) := output.scalar.map Prod.fst

def Generated.obligations (output : Generated) (unit : Driver.Job) :=
  inventory unit.sources unit.analysis.packageInfo output.checks output.extra

structure Tools (Artifact : Type) where
  parse : Driver.Job → Nat → Prop
  generate : Driver.Job → Generated → Nat → Prop
  eliminated : Driver.Job → Nat → Check → Prop
  prove : Driver.Job → Generated → Nat → Prop
  verifyFixedLibrary : Driver.Job → Nat → Prop
  build : Driver.Job → Artifact → Nat → Prop
  execute : Artifact → Sequence.Environment → Output.Runtime.ProcessResult → Prop

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Driver.Host}
  {Artifact : Type} {tools : Tools Artifact}

structure Coverage (tools : Tools Artifact) (unit : Driver.Job) (checks : List Check)
    (output : Generated) : Prop where
  source : ∀ check i, (check, i) ∈ output.scalar →
    ∃ schema, checks[i]? = some schema ∧ check.Refines schema
  complete : ∀ i schema, checks[i]? = some schema →
    tools.eliminated unit i schema ∨ ∃ check, (check, i) ∈ output.scalar ∧ check.Refines schema
  structural : ∀ d, d ∈ output.extra ↔ d ∈ duties unit.analysis.packageInfo

/-- Input to the bounded external completion assumption. In particular the
solver is never asked for a completeness property of arbitrary SPARK input. -/
structure Checked (unit : Driver.Job) (output : Generated) : Prop where
  scalar : BoundedFragment output.checks
  structural : ∀ d ∈ output.extra, Required unit.analysis.packageInfo d
  finished : Finished (output.obligations unit)

/-- Each external phase has the same complete job as its argument. Generation
fidelity, permitted static elimination, bounded solver completion and native
compilation are separate external premises. No discharge fact, effect, source
interpretation, ALI success or execution witness is supplied by the caller. -/
structure Contract (ctx : Context) (host : Driver.Host) (tools : Tools Artifact) : Prop where
  parseCompletes : ∀ {sources} (reading : Reading ctx sources), ∃ n, tools.parse (Driver.job host reading) n
  parseFaithful : ∀ unit n, tools.parse unit n →
    ∃ reading : Reading ctx unit.sources, unit = Driver.job host reading
  generationCompletes : ∀ unit n, tools.parse unit n → ∃ output k, tools.generate unit output k
  generationFaithful : ∀ {sources} (reading : Reading ctx sources) output k,
    tools.generate (Driver.job host reading) output k → Coverage tools (Driver.job host reading) reading.checks output
  boundedProofCompletes : ∀ unit output k, tools.generate unit output k → Checked unit output →
    ∃ n, tools.prove unit output n
  fixedLibraryProofCompletes : ∀ unit n, tools.parse unit n → ∃ k, tools.verifyFixedLibrary unit k
  buildCompletes : ∀ unit n, tools.parse unit n → ∃ artifact k, tools.build unit artifact k
  compilationPreserves : ∀ {sources} (reading : Reading ctx sources) artifact k,
    tools.build (Driver.job host reading) artifact k →
      ∀ environment result, tools.execute artifact environment result → result = reading.observe environment
  compilationRealizes : ∀ {sources} (reading : Reading ctx sources) artifact k,
    tools.build (Driver.job host reading) artifact k →
      ∀ environment, tools.execute artifact environment (reading.observe environment)

variable {output : Generated}

theorem Coverage.scalar_source {unit checks} (cover : Coverage tools unit checks output)
    {check} (member : check ∈ output.checks) : ∃ schema ∈ checks, check.Refines schema := by
  obtain ⟨⟨_, i⟩, found, rfl⟩ := List.mem_map.mp member
  obtain ⟨schema, selected, refines⟩ := cover.source _ i found
  exact ⟨schema, List.mem_iff_getElem?.mpr ⟨i, selected⟩, refines⟩

theorem checked (reading : Reading ctx sources)
    (cover : Coverage tools (Driver.job host reading) reading.checks output) :
    Checked (Driver.job host reading) output := by
  have fragment : BoundedFragment output.checks := by
    intro check member
    obtain ⟨schema, present, refined⟩ := cover.scalar_source member
    exact Check.fragment_of_refines refined (reading.fragment schema present)
  have required : ∀ d ∈ output.extra, Required reading.metadata d :=
    fun d member => duties_exact.mp ((cover.structural d).mp member)
  refine ⟨fragment, required, discharge reading ?_ required⟩
  apply (Semantics.discharge_iff _).mpr
  intro obligation member
  obtain ⟨check, present, rfl⟩ := List.mem_map.mp member
  exact Check.fragment_discharge (fragment check present)

/-- The previous endpoint remains available as a projection on this job.
The construction below uses the same generated value in both projected
relations and preserves the exact step count of the extended run. -/
def Tools.project (tools : Tools Artifact) (unit : Driver.Job) :
    Silver.ApplicationPackageOriginal.OriginalTools.Tools Artifact where
  parse := fun sources n => sources = unit.sources ∧ tools.parse unit n
  generate := fun sources checks n =>
    sources = unit.sources ∧ ∃ output, tools.generate unit output n ∧ checks = output.checks
  prove := fun checks n => ∃ output, tools.prove unit output n ∧ checks = output.checks
  verifyFixedLibrary := tools.verifyFixedLibrary unit
  build := fun sources artifact n => sources = unit.sources ∧ tools.build unit artifact n
  execute := tools.execute

/-- Keep the concrete generated inventory and both solver invocations.
The step index is precisely the sum used by OriginalTools.Pipeline. -/
structure Run (tools : Tools Artifact) (unit : Driver.Job) (output : Generated)
    (artifact : Artifact) (steps : Nat) : Prop where
  checked : Checked unit output
  phases : ∃ p g v l b, tools.parse unit p ∧ tools.generate unit output g ∧
    tools.prove unit output v ∧ tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧
    steps = p + g + v + l + b

theorem Run.project {artifact steps} (contract : Contract ctx host tools) (reading : Reading ctx sources)
    (ran : Run tools (Driver.job host reading) output artifact steps) :
    CurrentTools.CheckedExecution (tools.project (Driver.job host reading)) reading artifact steps := by
  obtain ⟨p, g, v, l, b, parsed, generated, proved, library, built, rfl⟩ := ran.phases
  obtain ⟨discharged, terminates⟩ := reading.discharge
  refine ⟨⟨reading.fragment, discharged, terminates,
    .complete (checks := output.checks) (parseSteps := p) (generateSteps := g) (proofSteps := v)
      (librarySteps := l) (buildSteps := b) ⟨rfl, parsed⟩ ⟨rfl, output, generated, rfl⟩
      ⟨output, proved, rfl⟩ library ⟨rfl, built⟩,
    fun other => (reading.observations other).2.1, reading.original.invalid_observation, ?_⟩,
    fun other => other.mainBounds, fun other => other.original.main.declarations.closedCallees,
    fun other => other.packageCalleeBounds, fun other => other.original_unit_ioLoaded,
    fun other => other.physicalReads⟩
  intro other
  refine ⟨(reading.observations other).1, ?_, ?_⟩
  · rintro _ n ⟨_, produced, generated', rfl⟩ _ present
    exact (contract.generationFaithful other produced n generated').scalar_source present
  · intro environment
    have realizes := contract.compilationRealizes other artifact b built environment
    refine ⟨(reading.observations other).2.2 environment, realizes, ?_, ?_⟩
    · intro result executed
      have same := contract.compilationPreserves other artifact b built environment result executed
      exact ⟨same, same.symm ▸ other.specified environment⟩
    · intro healthy
      rw [← other.healthy environment healthy]
      exact realizes

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
