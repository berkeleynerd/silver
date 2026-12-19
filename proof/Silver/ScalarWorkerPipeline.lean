module

public import Silver.ScalarWorkerDuties
public import Silver.ProtectedToolProject

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open PackageBindings Predicate
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Protected.Driver (Host Job)
open Silver.ApplicationPackageOriginal.OriginalTools (BoundedFragment)
open ScalarProcedures (World)

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Host} {Artifact : Type}

def Inventory.analysis (a : Inventory ctx sources) : ApplicationAdmission.AnalysisResult :=
  {accepted := true, packageInfo := a.original.finalInfo}

def Inventory.job (a : Inventory ctx sources) (host : Host) : Job :=
  Protected.Driver.select host sources a.analysis

theorem Inventory.mode (a : Inventory ctx sources) : Protected.mode a.analysis = true := by
  have owner := (a.bound 0).owner
  have name := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp owner).1).2
  simp only [validName, Bool.and_eq_true, decide_eq_true_eq] at name
  exact Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true (Nat.ne_of_gt name.1.2.2.2.1)⟩

open Protected.Driver in
theorem Inventory.prepared (reading : Inventory ctx sources) (host : Host) :
    let unit := reading.job host
    let locals : Locals := ⟨host, packageName sources reading.original.completed.info, true⟩
    unit.sources = sources ∧ unit.specification.2 = sources.unitSource .packageSpecification ∧
    unit.body.2 = sources.unitSource .packageBody ∧ unit.main = ("main.adb", sources.unitSource .mainBody) ∧
    unit.libraries = runtime ∧ unit.configuration = some ("ravenscar.adc", configurationText) ∧
    unit.project = ("program.gpr", (projectSources.eval locals ++ naming.eval locals) ++
      (globalPragmas ++ compiler.eval locals)) ∧
    unit.prove = proofCommand.eval locals ∧ unit.build = buildCommand.eval locals := by
  dsimp only [Inventory.job, select]
  rw [reading.mode]
  exact ⟨rfl, rfl, rfl, rfl, rfl,
    congrArg (fun text => some ("ravenscar.adc", text)) (configuration_exact _),
    congrArg (Prod.mk "program.gpr") (gpr_exact _), rfl, rfl⟩

/-- The ordinal on an emitted check is its position in the complete
initializer, action and function inventory. Structural witnesses are
accounted for separately, including both owners and all four routines. -/
structure Generated where
  scalar : List (Check × Nat)
  extra : List Duty

def Generated.checks (output : Generated) := output.scalar.map Prod.fst

def Generated.work (output : Generated) (a : Inventory ctx sources) :=
  obligations a output.checks output.extra

/-- The abstract transition is the effect of one given scheduler choice
on the compiled partition. It does not predict which choices the runtime
will select. A blocked choice can leave the state unchanged. -/
structure Tools (Artifact : Type) where
  parse : Job → Nat → Prop
  generate : Job → Generated → Nat → Prop
  eliminated : Job → Nat → Check → Prop
  prove : Job → Generated → Nat → Prop
  verifyFixedLibrary : Job → Nat → Prop
  build : Job → Artifact → Nat → Prop
  initial : Artifact → State → Prop
  transition : Artifact → World → State → Choice → Option (Visit) → State → Prop

variable {reading : Inventory ctx sources} {tools : Tools Artifact} {output : Generated}

/-- The producer may refine, split or eliminate scalar checks. Every
emitted check refers to an original position and every position has an
accounting. No worker duty can be eliminated or repeated. -/
structure Coverage (tools : Tools Artifact) (host : Host) (reading : Inventory ctx sources)
    (output : Generated) : Prop where
  source : ∀ check i, (check, i) ∈ output.scalar →
    ∃ schema, reading.checks[i]? = some schema ∧ check.Refines schema
  complete : ∀ i schema, reading.checks[i]? = some schema →
    tools.eliminated (reading.job host) i schema ∨
      ∃ check, (check, i) ∈ output.scalar ∧ check.Refines schema
  structural : output.extra.Perm duties

theorem Coverage.all {d} (cover : Coverage tools host reading output) :
    d ∈ output.extra ∧ d.Valid reading :=
  ⟨cover.structural.mem_iff.mpr (duties_exact d), semantic reading d⟩

structure Checked (reading : Inventory ctx sources) (output : Generated) : Prop where
  scalar : BoundedFragment output.checks
  structural : output.extra.Perm duties
  finished : Finished (output.work reading)

theorem checked (cover : Coverage tools host reading output) : Checked reading output := by
  have fragment : BoundedFragment output.checks := by
    intro check member
    obtain ⟨⟨_, i⟩, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨schema, source, refines⟩ := cover.source _ i present
    exact Check.fragment_of_refines refines
      (reading.fragment schema (List.mem_iff_getElem?.mpr ⟨i, source⟩))
  exact ⟨fragment, cover.structural, discharge reading output.extra fragment⟩

/-- Instantiated at an admitted suffix reading. The external tools supply
parsing, faithful generation, bounded solver completion and compilation of
this exact job. The compilation premise concerns initial state and each
individual transition. It supplies no prefix invariant, progress theorem,
successful report, or execution trace. -/
structure Contract (host : Host) (tools : Tools Artifact) (reading : Inventory ctx sources) : Prop where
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
    ∀ s, tools.initial artifact s ↔ ∃ locals, s = reading.program.initialWith locals
  compilationStep : ∀ artifact b, tools.build (reading.job host) artifact b →
    ∀ (world : World), world.Fits → ∀ s, Safe reading.program s → ∀ pick event t,
      tools.transition artifact world s pick event t ↔ Step reading.program world s pick event t

/-- Finite observations of the compiled transition relation. No safety
evidence is attached to a step or its state. -/
inductive Trace (tools : Tools Artifact) (artifact : Artifact) (world : World) :
    State → List (Choice) → List (Visit) → State → Prop
  | empty (s) : Trace tools artifact world s [] [] s
  | next {s pick event t rest visits final}
      (step : tools.transition artifact world s pick event t)
      (tail : Trace tools artifact world t rest visits final) :
      Trace tools artifact world s (pick :: rest) (event.toList ++ visits) final

def Tools.executed (tools : Tools Artifact) (artifact : Artifact) (world : World)
    (schedule : List (Choice)) (visits : List (Visit)) (final : State) : Prop :=
  ∃ first, tools.initial artifact first ∧ Trace tools artifact world first schedule visits final

variable {artifact : Artifact} {b : Nat} {world : World} {s t : State}
  {schedule : List (Choice)} {visits : List (Visit)}

theorem traces (contract : Contract host tools reading)
    (built : tools.build (reading.job host) artifact b) (permitted : world.Fits)
    (safe : Safe reading.program s) :
    Trace tools artifact world s schedule visits t ↔ ScalarWorkers.Prefix reading.program world s schedule visits t := by
  constructor
  · intro run
    induction run with
    | empty => exact .empty _
    | next step _ ih =>
      have source := (contract.compilationStep _ _ built world permitted _ safe _ _ _).mp step
      exact .next source (ih (source.safe reading.safety.checked permitted safe).1)
  · intro run
    induction run with
    | empty => exact .empty _
    | next step _ ih =>
      have compiled := (contract.compilationStep _ _ built world permitted _ safe _ _ _).mpr step
      exact .next compiled (ih (step.safe reading.safety.checked permitted safe).1)

/-- The private frame can hold arbitrary scalar values
at activation. Each transition is matched to the original ordinal, with
the exact post-acquisition world, store and pending integer retained. -/
structure Partition (tools : Tools Artifact) (reading : Inventory ctx sources) (artifact : Artifact) : Prop where
  initialized : ∀ strings input flag, ∃ e : reading.prefix.Elaboration strings input flag, ∀ locals,
    tools.initial artifact (reading.program.initialWith locals) ∧
    (reading.program.initialWith locals).store = Specification.loadOrderedComponents strings input flag 1 e.values
      ⟨Integer.emptyStore, Boolean.emptyStore⟩ e.readings
  exact : ∀ (world : World), world.Fits → ∀ locals schedule visits final,
    Trace tools artifact world (reading.program.initialWith locals) schedule visits final ↔
      ScalarWorkers.Prefix reading.program world (reading.program.initialWith locals) schedule visits final
  schedules : ∀ (world : World), world.Fits → ∀ (schedule : List (StaticTasks.Choice 2)) locals,
    ∃ visits final, Trace tools artifact world (reading.program.initialWith locals)
      (schedule.map reading.program.resolve) visits final
  safe : ∀ (world : World), world.Fits → ∀ schedule visits final,
    tools.executed artifact world schedule visits final →
    Safe reading.program final ∧
    History reading.program.schema world reading.program.operations reading.program.initial.store
      (visits.map Visit.request) (visits.map Visit.result) final.store ∧
    Transfer reading.program none visits final.worker.pending ∧
    (∀ visit ∈ visits, reading.program.schema.Fits visit.result.store ∧ visit.result.returned.events = []) ∧
    (final.queue reading.program).length ≤ 1 ∧
    ∃ choice event next, choice ≠ .environment ∧ tools.transition artifact world final choice event next ∧ next ≠ final

theorem partition (contract : Contract host tools reading)
    (built : tools.build (reading.job host) artifact b) :
    Partition tools reading artifact := by
  have start := contract.compilationInitial _ _ built
  have checked := reading.safety.checked
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro strings input flag
    obtain ⟨e⟩ := reading.prefix.elaborate strings input flag
    exact ⟨e, fun locals => ⟨(start _).mpr ⟨locals, rfl⟩, e.loaded.symm⟩⟩
  · exact fun _ permitted locals _ _ _ => traces contract built permitted (checked.initialWith locals)
  · intro world permitted schedule locals
    obtain ⟨visits, final, run⟩ := reading.safety.ordered world permitted schedule locals
    exact ⟨visits, final, (traces contract built permitted (checked.initialWith locals)).mpr run⟩
  · rintro world permitted schedule visits final ⟨first, initialized, ran⟩
    obtain ⟨locals, rfl⟩ := (start first).mp initialized
    have original := (traces contract built permitted (checked.initialWith locals)).mp ran
    obtain ⟨safe, history, transfers⟩ := original.safe checked permitted (checked.initialWith locals)
    obtain ⟨pick, event, next, worker, step, changed⟩ := checked.progress permitted safe
    exact ⟨safe, history, transfers,
      fun visit member => history.actions_fit _ (List.mem_map.mpr ⟨visit, member, rfl⟩),
      final.queue_bound _, pick, event, next, worker,
      (contract.compilationStep _ _ built world permitted _ safe _ _ _).mpr step, changed⟩

/-- All five phases carry the same job. The generated check list is the
very output supplied to the bounded proof invocation. -/
structure Run (tools : Tools Artifact) (host : Host) (reading : Inventory ctx sources) (output : Generated)
    (artifact : Artifact) (steps : Nat) : Prop where
  checked : Checked reading output
  phases : let unit := reading.job host
    ∃ p g v l b, tools.parse unit p ∧ tools.generate unit output g ∧
      tools.prove unit output v ∧ tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧
      steps = p + g + v + l + b

structure Execution (host : Host) (tools : Tools Artifact) (reading : Inventory ctx sources)
    (artifact : Artifact) (steps : Nat) : Prop where
  source : Finished (obligations reading reading.checks duties)
  scalar : ∀ check ∈ reading.checks, check.Valid
  required : duties.Nodup ∧ ∀ d, d ∈ duties ∧ d.Valid reading
  generated : ∃ output, Run tools host reading output artifact steps ∧ Coverage tools host reading output ∧
    (∀ check ∈ output.checks, check.Valid) ∧ output.extra.Nodup ∧ ∀ d, d ∈ output.extra ∧ d.Valid reading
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
    fun _ member => Check.fragment_valid (bounded.scalar _ member),
    cover.structural.nodup_iff.mpr unique, fun _ => cover.all⟩, partition contract built⟩

/-- Consistency witness for the tool contract at a selected reading. This
mathematical producer emits every source occurrence once. Its artifact is
the original job and its solver judgment is the finite discharge relation.
Physical tool behavior remains an external premise. -/
def modelTools (host : Host) (reading : Inventory ctx sources) : Tools Job where
  parse := fun unit p => unit = reading.job host ∧ p = 1
  generate := fun unit output g => unit = reading.job host ∧
    output = ⟨reading.checks.zipIdx, duties⟩ ∧ g = 1
  eliminated := fun _ _ _ => False
  prove := fun unit output v => unit = reading.job host ∧
    Semantics.DischargeSteps (output.work reading) true v
  verifyFixedLibrary := fun unit l => l = unit.libraries.length
  build := fun unit artifact b => unit = reading.job host ∧ artifact = unit ∧ b = 1
  initial := fun artifact s => artifact = reading.job host ∧ ∃ locals, s = reading.program.initialWith locals
  transition := fun artifact world s pick event t =>
    artifact = reading.job host ∧ Step reading.program world s pick event t

theorem model_contract (host : Host) (reading : Inventory ctx sources) :
    Contract host (modelTools host reading) reading where
  parseCompletes := ⟨1, rfl, rfl⟩
  generationCompletes := fun _ _ => ⟨_, 1, rfl, rfl, rfl⟩
  generationFaithful := by
    intro output g generated
    obtain ⟨_, rfl, _⟩ := generated
    refine ⟨?_, ?_, List.Perm.refl _⟩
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

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
