module

public import Silver.StaticTaskToolSafety
public import Silver.ProtectedToolProject

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Tool
open PackageBindings Predicate
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Protected.Driver (Host Job)
open Silver.ApplicationPackageOriginal.OriginalTools (BoundedFragment)
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {n : Nat}
  {r : OriginalPrefix ctx sources} {host : Host} {Artifact : Type}

def Reading.analysis (reading : Reading r n) : ApplicationAdmission.AnalysisResult :=
  { accepted := true, packageInfo := {r.completed.info with mainName := reading.mainName} }

def Reading.job (reading : Reading r n) (host : Host) : Job :=
  Protected.Driver.select host sources reading.analysis

theorem Reading.mode (reading : Reading r n) : Protected.mode reading.analysis = true := by
  let i := (⟨0, reading.safe.checked.nonempty⟩ : Fin n)
  have owner := (reading.safe.resolved i).owner
  have name := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp owner).1).2
  simp only [validName, Bool.and_eq_true, decide_eq_true_eq] at name
  exact Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (Nat.ne_of_gt name.1.2.2.2.1)⟩

open Protected.Driver in
theorem Reading.prepared (reading : Reading r n) (host : Host) :
    let unit := reading.job host
    let locals : Locals := ⟨host, packageName sources r.completed.info, true⟩
    unit.sources = sources ∧ unit.specification.2 = sources.unitSource .packageSpecification ∧
    unit.body.2 = sources.unitSource .packageBody ∧ unit.main = ("main.adb", sources.unitSource .mainBody) ∧
    unit.libraries = runtime ∧ unit.configuration = some ("ravenscar.adc", configurationText) ∧
    unit.project = ("program.gpr", (projectSources.eval locals ++ naming.eval locals) ++
      (globalPragmas ++ compiler.eval locals)) ∧
    unit.prove = proofCommand.eval locals ∧ unit.build = buildCommand.eval locals := by
  dsimp only [Reading.job, select]
  rw [reading.mode]
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    congrArg (fun text => some ("ravenscar.adc", text)) (configuration_exact _),
    congrArg (Prod.mk "program.gpr") (gpr_exact _), rfl, rfl⟩

/-- The index counts all source checks, starting with the component
initializers and then each operation group in completion order. -/
structure Generated (n : Nat) where
  scalar : List (Check × Nat)
  extra : List (Duty n)

def Generated.checks (output : Generated n) := output.scalar.map Prod.fst

def Generated.obligations (output : Generated n) (reading : Reading r n) :=
  inventory reading output.checks output.extra

/-- The abstract transition is the effect of one given scheduler choice
on the compiled partition. It does not predict which choices the runtime
will select. A blocked choice can leave the state unchanged. -/
structure Tools (n : Nat) (Artifact : Type) where
  parse : Job → Nat → Prop
  generate : Job → Generated n → Nat → Prop
  eliminated : Job → Nat → Check → Prop
  prove : Job → Generated n → Nat → Prop
  verifyFixedLibrary : Job → Nat → Prop
  build : Job → Artifact → Nat → Prop
  initial : Artifact → State n → Prop
  transition : Artifact → World → State n → Choice n → Option (Visit n) → State n → Prop

variable {reading : Reading r n} {tools : Tools n Artifact} {output : Generated n}

/-- Refinement and legitimate scalar elimination are external producer
premises. Structural coverage uses membership as on the finite route.
Repeated checks must all discharge. The multiplicity of physical report
records is a separate property of the assessment. -/
structure Coverage (tools : Tools n Artifact) (host : Host) (reading : Reading r n)
    (output : Generated n) : Prop where
  source : ∀ check i, (check, i) ∈ output.scalar →
    ∃ schema, reading.checks[i]? = some schema ∧ check.Refines schema
  complete : ∀ i schema, reading.checks[i]? = some schema →
    tools.eliminated (reading.job host) i schema ∨
      ∃ check, (check, i) ∈ output.scalar ∧ check.Refines schema
  structural : ∀ d, d ∈ output.extra ↔ d ∈ duties reading

theorem Coverage.exact {d} (cover : Coverage tools host reading output) :
    d ∈ output.extra ↔ Required reading d :=
  (cover.structural d).trans duties_exact

theorem Coverage.worker (cover : Coverage tools host reading output) (i : Fin n)
    (site : Site) (kind : WorkerCheck) :
    Duty.worker i site kind ∈ output.extra ↔ site = reading.site i := by
  rw [cover.exact]
  constructor
  · intro required
    exact (semantic required).1
  · rintro rfl
    exact .worker i kind

/-- Only the bounded scalar fragment and these finite structural obligations
are inputs to the solver completion premise. Their validity and the finite
discharge execution are derived before invoking that premise. -/
structure Checked (reading : Reading r n) (output : Generated n) : Prop where
  scalar : BoundedFragment output.checks
  structural : ∀ d ∈ output.extra, Required reading d
  finished : Protected.Finished (output.obligations reading)

theorem checked (cover : Coverage tools host reading output) : Checked reading output := by
  have fragment : BoundedFragment output.checks := by
    intro check member
    obtain ⟨⟨_, i⟩, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨schema, source, refines⟩ := cover.source _ i present
    exact Check.fragment_of_refines refines
      (reading.fragment schema (List.mem_iff_getElem?.mpr ⟨i, source⟩))
  have required : ∀ d ∈ output.extra, Required reading d := fun _ member => cover.exact.mp member
  exact ⟨fragment, required, discharge fragment required⟩

/-- Instantiated at an admitted suffix reading. The external tools supply
parsing, faithful generation, bounded solver completion and compilation of
this exact job. The compilation premise concerns initial state and each
individual transition. It supplies no prefix invariant, progress theorem,
successful report, or execution trace. -/
structure Contract (host : Host) (tools : Tools n Artifact) (reading : Reading r n) : Prop where
  parseCompletes : ∃ p, tools.parse (reading.job host) p
  generationCompletes : ∀ p, tools.parse (reading.job host) p →
    ∃ output g, tools.generate (reading.job host) output g
  generationFaithful : ∀ output g, tools.generate (reading.job host) output g →
    Coverage tools host reading output
  boundedProofCompletes : ∀ output g, tools.generate (reading.job host) output g →
    Checked reading output → ∃ v, tools.prove (reading.job host) output v
  fixedLibraryProofCompletes : ∀ p, tools.parse (reading.job host) p →
    ∃ l, tools.verifyFixedLibrary (reading.job host) l
  buildCompletes : ∀ p, tools.parse (reading.job host) p →
    ∃ artifact b, tools.build (reading.job host) artifact b
  compilationInitial : ∀ artifact b, tools.build (reading.job host) artifact b →
    ∀ s, tools.initial artifact s ↔ s = reading.program.initial
  compilationStep : ∀ artifact b, tools.build (reading.job host) artifact b →
    ∀ (world : World), world.Fits → ∀ s, Safe reading.program s → ∀ pick event t,
      tools.transition artifact world s pick event t ↔ Step reading.program world s pick event t

/-- Finite observations of the compiled transition relation. No safety
evidence is attached to a step or its state. -/
inductive Trace (tools : Tools n Artifact) (artifact : Artifact) (world : World) :
    State n → List (Choice n) → List (Visit n) → State n → Prop
  | empty (s) : Trace tools artifact world s [] [] s
  | next {s pick event t rest visits final}
      (step : tools.transition artifact world s pick event t)
      (tail : Trace tools artifact world t rest visits final) :
      Trace tools artifact world s (pick :: rest) (event.toList ++ visits) final

def Tools.executed (tools : Tools n Artifact) (artifact : Artifact) (world : World)
    (schedule : List (Choice n)) (visits : List (Visit n)) (final : State n) : Prop :=
  ∃ first, tools.initial artifact first ∧ Trace tools artifact world first schedule visits final

variable {artifact : Artifact} {b : Nat} {world : World} {s t : State n}
  {schedule : List (Choice n)} {visits : List (Visit n)}

theorem traces (contract : Contract host tools reading)
    (built : tools.build (reading.job host) artifact b) (permitted : world.Fits)
    (safe : Safe reading.program s) :
    Trace tools artifact world s schedule visits t ↔ Prefix reading.program world s schedule visits t := by
  constructor
  · intro run
    induction run with
    | empty => exact .empty _
    | next step _ ih =>
      have source := (contract.compilationStep _ _ built world permitted _ safe _ _ _).mp step
      exact .next source (ih (source.safe reading.safe.checked permitted safe).1)
  · intro run
    induction run with
    | empty => exact .empty _
    | next step _ ih =>
      have compiled := (contract.compilationStep _ _ built world permitted _ safe _ _ _).mpr step
      exact .next compiled (ih (step.safe reading.safe.checked permitted safe).1)

/-- Every execution starts after the ordered initializer fold. Validity,
the exact action history and a progressing worker hold for every observed
prefix, including any prefix in which Main has already returned. -/
structure Partition (tools : Tools n Artifact) (reading : Reading r n) (artifact : Artifact) : Prop where
  initialized : ∀ strings input flag, ∃ e : r.Elaboration strings input flag, ∃ first,
    tools.initial artifact first ∧ first.phase = (fun _ => .dormant) ∧ first.mainReturned = false ∧
    first.store = Specification.loadOrderedComponents strings input flag 1 e.values
      ⟨Integer.emptyStore, Boolean.emptyStore⟩ e.readings
  exact : ∀ (world : World), world.Fits → ∀ schedule visits final,
    tools.executed artifact world schedule visits final ↔
      Prefix reading.program world reading.program.initial schedule visits final
  schedules : ∀ (world : World), world.Fits → ∀ schedule,
    ∃ visits final, tools.executed artifact world schedule visits final
  safe : ∀ (world : World), world.Fits → ∀ schedule visits final,
    tools.executed artifact world schedule visits final →
    Safe reading.program final ∧
    History r.spec.info.stateSchema world reading.safe.table.operations reading.program.initial.store
      (visits.map fun v => reading.program.request v.worker) (visits.map Visit.result) final.store ∧
    (∀ visit ∈ visits, visit.result.returned.outputs = [] ∧ visit.result.returned.events = []) ∧
    ∃ i event next, tools.transition artifact world final (.worker i) event next ∧ next ≠ final

theorem partition (contract : Contract host tools reading)
    (built : tools.build (reading.job host) artifact b) :
    Partition tools reading artifact := by
  have start := contract.compilationInitial _ _ built
  have initial := (start reading.program.initial).mpr rfl
  have same (world : World) (permitted : world.Fits) (schedule visits final) :
      tools.executed artifact world schedule visits final ↔
      Prefix reading.program world reading.program.initial schedule visits final := by
    have agreement := traces (schedule := schedule) (visits := visits) (t := final)
      contract built permitted reading.safe.checked.initial
    constructor
    · rintro ⟨first, started, ran⟩
      cases (start first).mp started
      exact agreement.mp ran
    · intro run
      exact ⟨_, initial, agreement.mpr run⟩
  refine ⟨?_, same, ?_, ?_⟩
  · intro strings input flag
    obtain ⟨e, loaded, _⟩ := reading.safe.initialized strings input flag
    exact ⟨e, _, initial, rfl, rfl, loaded.symm⟩
  · intro world permitted schedule
    obtain ⟨visits, final, run⟩ := reading.safe.schedules world permitted schedule
    exact ⟨visits, final, (same world permitted schedule visits final).mpr run⟩
  · intro world permitted schedule visits final run
    obtain ⟨safe, history, quiet, i, event, next, step, changed⟩ :=
      reading.safe.prefixes world permitted schedule visits final ((same world permitted schedule visits final).mp run)
    exact ⟨safe, history, quiet, i, event, next,
      (contract.compilationStep _ _ built world permitted _ safe _ _ _).mpr step, changed⟩

/-- All five phases carry the same job. The generated check list is the
very output supplied to the bounded proof invocation. -/
structure Run (tools : Tools n Artifact) (host : Host) (reading : Reading r n) (output : Generated n)
    (artifact : Artifact) (steps : Nat) : Prop where
  checked : Checked reading output
  phases : let unit := reading.job host
    ∃ p g v l b, tools.parse unit p ∧ tools.generate unit output g ∧
      tools.prove unit output v ∧ tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧
      steps = p + g + v + l + b

structure Execution (host : Host) (tools : Tools n Artifact) (reading : Reading r n)
    (artifact : Artifact) (steps : Nat) : Prop where
  source : Protected.Finished (inventory reading reading.checks (duties reading))
  scalar : ∀ check ∈ reading.checks, check.Valid
  required : ∀ d, Required reading d → d ∈ duties reading ∧ d.Valid reading
  generated : ∃ output, Run tools host reading output artifact steps ∧ Coverage tools host reading output ∧
    (∀ check ∈ output.checks, check.Valid) ∧ (∀ d, d ∈ output.extra ↔ Required reading d) ∧
    ∀ d ∈ output.extra, d.Valid reading
  partition : Partition tools reading artifact

theorem automatic_pipeline (contract : Contract host tools reading) :
    ∃ artifact steps, Execution host tools reading artifact steps := by
  obtain ⟨finished, scalar, required⟩ := complete reading
  obtain ⟨p, parsed⟩ := contract.parseCompletes
  obtain ⟨output, g, generated⟩ := contract.generationCompletes p parsed
  have cover := contract.generationFaithful output g generated
  have bounded := checked cover
  obtain ⟨v, proved⟩ := contract.boundedProofCompletes output g generated bounded
  obtain ⟨l, library⟩ := contract.fixedLibraryProofCompletes p parsed
  obtain ⟨artifact, b, built⟩ := contract.buildCompletes p parsed
  have ran : Run tools host reading output artifact (p + g + v + l + b) :=
    ⟨bounded, p, g, v, l, b, parsed, generated, proved, library, built, rfl⟩
  exact ⟨artifact, _, finished, scalar, required, ⟨output, ran, cover,
    fun _ member => Check.fragment_valid (bounded.scalar _ member), fun _ => cover.exact,
    fun _ member => semantic (bounded.structural _ member)⟩, partition contract built⟩

/-- Consistency witness for the tool contract at a selected reading. This
mathematical producer emits every source occurrence once. Its artifact is
the original job and its solver judgment is the finite discharge relation.
Physical tool behavior remains an external premise. -/
def modelTools (host : Host) (reading : Reading r n) : Tools n Job where
  parse := fun unit p => unit = reading.job host ∧ p = 1
  generate := fun unit output g => unit = reading.job host ∧
    output = ⟨reading.checks.zipIdx, duties reading⟩ ∧ g = 1
  eliminated := fun _ _ _ => False
  prove := fun unit output v => unit = reading.job host ∧
    Semantics.DischargeSteps (output.obligations reading) true v
  verifyFixedLibrary := fun unit l => l = unit.libraries.length
  build := fun unit artifact b => unit = reading.job host ∧ artifact = unit ∧ b = 1
  initial := fun artifact s => artifact = reading.job host ∧ s = reading.program.initial
  transition := fun artifact world s pick event t =>
    artifact = reading.job host ∧ Step reading.program world s pick event t

theorem model_contract (host : Host) (reading : Reading r n) :
    Contract host (modelTools host reading) reading where
  parseCompletes := ⟨1, rfl, rfl⟩
  generationCompletes := fun _ _ => ⟨_, 1, rfl, rfl, rfl⟩
  generationFaithful := by
    intro output g generated
    obtain ⟨_, rfl, _⟩ := generated
    refine ⟨?_, ?_, fun _ => Iff.rfl⟩
    · intro check index present
      exact ⟨check, List.mk_mem_zipIdx_iff_getElem?.mp present, Check.refines_refl _⟩
    · intro index schema found
      exact .inr ⟨schema, List.mk_mem_zipIdx_iff_getElem?.mpr found, Check.refines_refl _⟩
  boundedProofCompletes := by
    intro output g _ bounded
    obtain ⟨steps, _, ran⟩ := bounded.finished.2
    exact ⟨steps, rfl, ran⟩
  fixedLibraryProofCompletes := fun _ _ => ⟨_, rfl⟩
  buildCompletes := fun _ _ => ⟨_, 1, rfl, rfl, rfl⟩
  compilationInitial := fun _ _ built _ => ⟨And.right, fun same => ⟨built.2.1, same⟩⟩
  compilationStep := fun _ _ built _ _ _ _ _ _ _ => ⟨And.right, fun step => ⟨built.2.1, step⟩⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Tool
