module

public import Silver.StaticTaskAccepted
public import Silver.StaticTaskProjection
public import Silver.ProtectedToolNative

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools (Context)
open CurrentTools.Protected.Driver

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {bounded : sources.Representable}
  {host : Host} {a : Inventory ctx sources}

/-- Analyze and Inspect_Tasks see the same packed originals. An absent
inventory corresponds to the empty topology in No_Tasks. The rendered
selector tests the finite answer first. -/
def inspection (ctx : Context) (sources : ApplicationUnits.Bundle) (bounded : sources.Representable) :
    Gate.Inspection :=
  match inspect ctx sources bounded with
  | some a => ⟨a.original.finalInfo, a.original.workers⟩
  | none => Gate.noTasks

def dispatch (ctx : Context) (sources : ApplicationUnits.Bundle) (bounded : sources.Representable)
    (host : Host) (cmd : Gate.Command) :=
  Gate.selection.dispatch host cmd sources (ctx.answer sources bounded) (inspection ctx sources bounded)

theorem finite_dispatch (reading : CurrentTools.Reading ctx sources) (host : Host) (cmd : Gate.Command) :
    dispatch ctx sources reading.represented host cmd =
      (if cmd = .check then .checked else .compile (job host reading) [] (cmd == .run)) ∧
    Gate.Original (ctx.answer sources reading.represented) (inspection ctx sources reading.represented)
      (job host reading) [] ∧
    routeWith (job host reading) [] = route (job host reading) := by
  refine ⟨?_, rfl, finite_route _⟩
  rw [dispatch, Gate.Selection.dispatch, ite_eq_left reading.accepted]
  rfl

theorem task_dispatch (declined : (ctx.answer sources bounded).accepted = false)
    (admitted : inspect ctx sources bounded = some a) (host : Host) (cmd : Gate.Command) :
    dispatch ctx sources bounded host cmd =
      (if cmd = .check then .checked
       else .compile (a.reading.job host) a.original.workers (cmd == .run)) ∧
    Gate.Original (ctx.answer sources bounded) (inspection ctx sources bounded)
      (a.reading.job host) a.original.workers := by
  have same : inspection ctx sources bounded = ⟨a.original.finalInfo, a.original.workers⟩ := by
    rw [inspection, admitted]
  constructor
  · rw [dispatch, Gate.Selection.dispatch, ite_eq_right (Bool.eq_false_iff.mp declined), same]
    simp only [Gate.selection, Gate.empty_test a.present, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rw [Gate.Original, same, Gate.empty_test a.present]
    exact ⟨rfl, rfl⟩

theorem rejected_iff (ctx : Context) (sources : ApplicationUnits.Bundle) (bounded : sources.Representable)
    (host : Host) (cmd : Gate.Command) :
    dispatch ctx sources bounded host cmd = .rejected ↔
      (ctx.answer sources bounded).accepted = false ∧ inspect ctx sources bounded = none := by
  cases first : (ctx.answer sources bounded).accepted with
  | true =>
    simp only [dispatch, Gate.Selection.dispatch, first, ↓reduceIte, Gate.Arguments.invoke]
    split <;> simp
  | false =>
    cases second : inspect ctx sources bounded with
    | none =>
      simp [dispatch, Gate.Selection.dispatch, first, inspection, second, Gate.selection,
        Gate.noTasks, Gate.CountTest.eval]
    | some a =>
      rw [(task_dispatch first second host cmd).1]
      split <;> simp

/-- The successful task route contains exactly one assessment, between
the two reports, with the original comparisons on both sides of Build. -/
theorem task_route_exact (a : Inventory ctx sources) (host : Host) :
    let unit := a.reading.job host
    routeWith unit a.original.workers =
      writes unit ++ [.prove unit, .packageReport unit, .assess unit, .mainReport unit,
        .libraryReports unit, .libraries (.same .afterProof) unit.libraries] ++
      compared unit .afterProof ++ [.build unit] ++ compared unit .afterBuild ++
      [.libraries (.same .afterBuild) unit.libraries, .publish] := by
  exact Phases.task_route_exact _ _ a.reading.mode

/-- Even with arbitrary responses to *all other* requests the early return
on a failed task assessment precludes the Main reader, Build and Publish. -/
theorem assessment_failed (a : Inventory ctx sources) (host : Host)
    (ok : CurrentTools.Protected.Driver.Request → Bool)
    (failed : ok (.assess (a.reading.job host)) = false) :
    let unit := a.reading.job host
    let trace := run ok (routeWith unit a.original.workers)
    .mainReport unit ∉ trace ∧ .build unit ∉ trace ∧ .publish ∉ trace := by
  exact Phases.assessment_failed _ _ a.reading.mode ok failed

variable {n : Nat} {Artifact : Type} {tools : Tools n Artifact} {artifact : Artifact}
  {output : Generated n} {workspace : Workspace} {steps : Nat}

def phases (tools : Tools n Artifact) (output : Generated n) (artifact : Artifact) : Phases where
  proof unit := ∃ p g v, tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v
  library unit := ∃ l, tools.verifyFixedLibrary unit l
  build unit := ∃ b, tools.build unit artifact b

def acceptsTask (tools : Tools n Artifact) (output : Generated n) (artifact : Artifact) :=
  (phases tools output artifact).accepts

theorem task_requests_iff {r : OriginalPrefix ctx sources} {reading : Reading r n}
    (ran : Run tools host reading output artifact steps) (stable : Stable (reading.job host) workspace)
    (workers : Gate.Workers) (responses : Gate.TaskReports) (libraries : List (String × String)) :
    let unit := reading.job host
    let ok := acceptsTask tools output artifact workspace workers responses libraries
    .publish ∈ run ok (routeWith unit workers) ↔
      ReportsMatch responses unit workers ∧ libraries = unit.libraries := by
  obtain ⟨p, g, v, l, b, parsed, generated, proved, verified, built, _⟩ := ran.phases
  exact (phases tools output artifact).requests_iff reading.mode
    ⟨⟨p, g, v, parsed, generated, proved⟩, ⟨l, verified⟩, ⟨b, built⟩⟩ stable workers responses libraries

/-- Both commands and the project are evaluated from the expressions
used to reconstruct Compile. The singleton's configuration has its own
file. None of these expressions injects bytes into an author unit. -/
structure PreparedTask (host : Host) (a : Inventory ctx sources) (unit : Job) : Prop where
  driver : Source.driver = String.ofList driverSource
  metadata : Source.applicationReportMetadata = String.ofList metadataSource
  same : unit = a.reading.job host
  original : unit.sources = sources ∧ unit.analysis.packageInfo = a.original.finalInfo ∧
    unit.analysis.accepted = true ∧ sources.Valid ∧ unit.analysis.packageInfo.units = sources.units ∧
    PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ unit.analysis.packageInfo = true
  main : unit.analysis.packageInfo.mainAcquiresProtected = false ∧
    unit.analysis.packageInfo.mainDirectCallees = PackageBindings.emptyRoutineSet ∧ Duty.Valid a.reading .main
  assessed : Gate.taskCall.inputs unit a.original.workers =
    ⟨unit, a.original.workers, "obj/gnatprove", stem (packageName sources a.original.finalInfo)⟩
  contexts : Gate.packageInput unit a.original.workers = ⟨unit, a.original.workers, .packageUnit, some false⟩ ∧
    Gate.mainInput unit a.original.workers (some false) = ⟨unit, a.original.workers, .main, some false⟩
  inputs :
    let locals : Locals := ⟨host, packageName sources a.original.completed.info, true⟩
    unit.sources = sources ∧ unit.specification.2 = sources.unitSource .packageSpecification ∧
    unit.body.2 = sources.unitSource .packageBody ∧ unit.main = ("main.adb", sources.unitSource .mainBody) ∧
    unit.libraries = runtime ∧ unit.configuration = some ("ravenscar.adc", configurationText) ∧
    unit.project = ("program.gpr", (projectSources.eval locals ++ naming.eval locals) ++
      (globalPragmas ++ compiler.eval locals)) ∧
    unit.prove = proofCommand.eval locals ∧ unit.build = buildCommand.eval locals

theorem prepared_task (host : Host) (a : Inventory ctx sources) :
    PreparedTask host a (a.reading.job host) :=
  ⟨driver_exact, metadata_exact, rfl,
    ⟨rfl, rfl, rfl, a.original.valid, a.layout, a.final⟩,
    ⟨(main_empty a.original).2.2, (main_empty a.original).2.1, semantic .main⟩,
    Gate.taskCall_inputs _ _, ⟨Gate.package_input _ _, Gate.main_input _ _ _⟩, a.reading.prepared host⟩

/-- The workload is independent of evidence pruning. Its worker sites
use each original declaration and selected call, including two workers
choosing the same routine. The very same generated output, artifact and
step count occur in the trace and in the automatic tool execution. -/
structure Guarded (a : Inventory ctx sources) (host : Host) (tools : Tools a.original.workers.length Artifact)
    (workspace : Workspace) (responses : Gate.TaskReports) (libraries : List (String × String))
    (artifact : Artifact) (steps : Nat) : Prop where
  prepared : PreparedTask host a (a.reading.job host)
  execution : Execution host tools a.reading artifact steps
  main : ∀ answer,
    responses.throughMain (a.reading.job host) a.original.workers answer =
      .ok (true, ⟨some false, some (some false),
        responses.mainProof (Gate.mainInput (a.reading.job host) a.original.workers (some false))⟩) ↔
      ReportsMatch responses (a.reading.job host) a.original.workers
  trace :
    let unit := a.reading.job host
    ∃ output, Run tools host a.reading output artifact steps ∧ Coverage tools host a.reading output ∧
      (∀ (i : Fin a.original.workers.length) (kind : WorkerCheck),
        let worker := a.worker i
        let site : Site := ⟨worker.declaration, worker.objectName, worker.operationName, worker.target⟩
        Duty.worker i site kind ∈ output.extra ∧ Duty.Valid a.reading (.worker i site kind)) ∧
      (.publish ∈ run (acceptsTask tools output artifact workspace a.original.workers responses libraries)
        (routeWith unit a.original.workers) ↔ ReportsMatch responses unit a.original.workers ∧
          libraries = unit.libraries)

theorem guarded {taskTools : Tools a.original.workers.length Artifact}
    (execution : Execution host taskTools a.reading artifact steps)
    (stable : Stable (a.reading.job host) workspace) (responses : Gate.TaskReports)
    (libraries : List (String × String)) :
    Guarded a host taskTools workspace responses libraries artifact steps := by
  obtain ⟨output, ran, cover, _, required, valid⟩ := execution.generated
  refine ⟨prepared_task host a, execution, through_main_iff a.present responses _,
    output, ran, cover, ?_, task_requests_iff ran stable a.original.workers responses libraries⟩
  intro i kind
  have present := (required _).mpr (Required.worker i kind)
  exact ⟨present, valid _ present⟩

/-- check returns after admission. compile and run invoke the same job,
differing only at publication. The result below holds for every supplied
report outcome and makes no assumption of Silver policy success. -/
theorem automatic {taskTools : Tools a.original.workers.length Artifact}
    (declined : (ctx.answer sources bounded).accepted = false)
    (admitted : inspect ctx sources bounded = some a)
    (contract : Contract host taskTools a.reading)
    (stable : Stable (a.reading.job host) workspace) (responses : Gate.TaskReports)
    (libraries : List (String × String)) :
    (∀ cmd, dispatch ctx sources bounded host cmd =
      if cmd = .check then .checked else .compile (a.reading.job host) a.original.workers (cmd == .run)) ∧
    Gate.Original (ctx.answer sources bounded) (inspection ctx sources bounded) (a.reading.job host)
      a.original.workers ∧
    ∃ artifact steps, Guarded a host taskTools workspace responses libraries artifact steps := by
  obtain ⟨artifact, steps, execution⟩ := a.automatic contract
  exact ⟨fun cmd => (task_dispatch declined admitted host cmd).1,
    (task_dispatch declined admitted host .compile).2, artifact, steps, guarded execution stable responses libraries⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
