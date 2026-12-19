module

public import Silver.ScalarWorkerSelection
public import Silver.TaskToolRequests

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
open ApplicationUnits PackageBindings ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools (Context)
open CurrentTools.Protected.Driver
open StaticTasks.Tool.Driver (Phases ReportsMatch through_main_iff)

variable {ctx : Context} {sources : Bundle} {bounded : sources.Representable}
  {host : Host} {a : Inventory ctx sources} {Artifact : Type}

/-- The common task gate passes the job and ordered worker base rows
unchanged. The scalar projection retains the private suffix on each row. -/
structure Prepared (host : Host) (a : Inventory ctx sources) (unit : Job) : Prop where
  same : unit = a.job host
  originals : unit.sources = sources ∧ unit.analysis.packageInfo = a.original.finalInfo ∧
    unit.analysis.accepted = true ∧ sources.Valid ∧ unit.analysis.packageInfo.units = sources.units ∧
    completeMetadata ⟨1, sources.pool.take sources.used⟩ unit.analysis.packageInfo = true
  main : unit.analysis.packageInfo.mainAcquiresProtected = false ∧
    unit.analysis.packageInfo.mainDirectCallees = emptyRoutineSet ∧ Duty.Valid a .main
  tasks : a.topology.workers = a.original.workers ∧ a.topology.shared.workers.length = 2
  assessed : Gate.taskCall.inputs unit a.topology.shared.workers =
    ⟨unit, a.topology.shared.workers, "obj/gnatprove", stem (packageName sources a.original.finalInfo)⟩
  contexts : Gate.packageInput unit a.topology.shared.workers =
    ⟨unit, a.topology.shared.workers, .packageUnit, some false⟩ ∧
    Gate.mainInput unit a.topology.shared.workers (some false) =
      ⟨unit, a.topology.shared.workers, .main, some false⟩
  inputs :
    let locals : Locals := ⟨host, packageName sources a.original.completed.info, true⟩
    unit.specification.2 = sources.unitSource .packageSpecification ∧
    unit.body.2 = sources.unitSource .packageBody ∧ unit.main = ("main.adb", sources.unitSource .mainBody) ∧
    unit.libraries = runtime ∧ unit.configuration = some ("ravenscar.adc", configurationText) ∧
    unit.project = ("program.gpr", (projectSources.eval locals ++ naming.eval locals) ++
      (globalPragmas ++ compiler.eval locals)) ∧
    unit.prove = proofCommand.eval locals ∧ unit.build = buildCommand.eval locals

theorem prepared (host : Host) (a : Inventory ctx sources) : Prepared host a (a.job host) :=
  ⟨rfl, ⟨rfl, rfl, rfl, a.original.valid, a.layout, a.final⟩,
    ⟨a.prefix.main_empty.2.2, a.prefix.main_empty.2.1, semantic a .main⟩,
    ⟨a.recover, by simp only [Inventory.topology, List.length_map, (roles a).2.two]⟩,
    Gate.taskCall_inputs _ _, ⟨Gate.package_input _ _, Gate.main_input _ _ _⟩, (a.prepared host).2⟩

def phases (tools : Tools Artifact) (output : Generated) (artifact : Artifact) : Phases where
  proof unit := ∃ p g v, tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v
  library unit := ∃ l, tools.verifyFixedLibrary unit l
  build unit := ∃ b, tools.build unit artifact b

variable {tools : Tools Artifact} {artifact : Artifact} {steps : Nat}
  {workspace : Workspace} {output : Generated}

/-- The proof, report assessment and build refer to one selected job,
including when the producer has eliminated every arithmetic check. -/
theorem requests_iff (ran : Run tools host a output artifact steps)
    (stable : Stable (a.job host) workspace) (responses : Gate.TaskReports)
    (libraries : List (String × String)) :
    let unit := a.job host
    let workers := a.topology.shared.workers
    let ok := (phases tools output artifact).accepts workspace workers responses libraries
    .publish ∈ run ok (routeWith unit workers) ↔
      ReportsMatch responses unit workers ∧ libraries = unit.libraries := by
  obtain ⟨p, g, v, l, b, parsed, generated, proved, verified, built, _⟩ := ran.phases
  exact (phases tools output artifact).requests_iff a.mode
    ⟨⟨p, g, v, parsed, generated, proved⟩, ⟨l, verified⟩, ⟨b, built⟩⟩ stable _ responses libraries

theorem assessment_failed (host : Host) (a : Inventory ctx sources) (ok : CurrentTools.Protected.Driver.Request → Bool)
    (failed : ok (.assess (a.job host)) = false) :
    let unit := a.job host
    let trace := run ok (routeWith unit a.topology.shared.workers)
    .mainReport unit ∉ trace ∧ .build unit ∉ trace ∧ .publish ∉ trace :=
  Phases.assessment_failed (a.job host) a.topology.shared.workers a.mode ok failed

theorem through_main (host : Host) (a : Inventory ctx sources) (responses : Gate.TaskReports)
    (answer : Job → Option Bool) :
    let unit := a.job host
    let workers := a.topology.shared.workers
    responses.throughMain unit workers answer =
      .ok (true, ⟨some false, some (some false), responses.mainProof (Gate.mainInput unit workers (some false))⟩) ↔
    ReportsMatch responses unit workers :=
  through_main_iff a.nonempty responses _ answer

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
