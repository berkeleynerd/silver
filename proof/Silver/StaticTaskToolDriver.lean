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

theorem through_main_iff {workers : Gate.Workers} (present : workers ≠ [])
    (responses : Gate.TaskReports) (unit : Job) (answer : Job → Option Bool) :
    responses.throughMain unit workers answer =
      .ok (true, ⟨some false, some (some false), responses.mainProof (Gate.mainInput unit workers (some false))⟩) ↔
    ReportsMatch responses unit workers := by
  rw [Gate.TaskReports.throughMain, Gate.task_gate present]
  cases pkg : (responses.packageProof (Gate.packageInput unit workers)).usable <;>
    cases assessed : responses.assess (Gate.taskCall.inputs unit workers) <;>
    cases main : (responses.mainProof (Gate.mainInput unit workers (some false))).usable <;>
    simp [ReportsMatch, pkg, assessed, main]

/-- The successful task route contains exactly one assessment, between
the two reports, with the original comparisons on both sides of Build. -/
theorem task_route_exact (a : Inventory ctx sources) (host : Host) :
    let unit := a.reading.job host
    routeWith unit a.original.workers =
      writes unit ++ [.prove unit, .packageReport unit, .assess unit, .mainReport unit,
        .libraryReports unit, .libraries (.same .afterProof) unit.libraries] ++
      compared unit .afterProof ++ [.build unit] ++ compared unit .afterBuild ++
      [.libraries (.same .afterBuild) unit.libraries, .publish] := by
  have selected : CurrentTools.Protected.mode (a.reading.job host).analysis = true := a.reading.mode
  simp only [task_route _ _ selected, route_exact, reports, selected, ↓reduceIte, List.append_assoc,
    List.cons_append, List.nil_append]

private theorem after_failed (ok : CurrentTools.Protected.Driver.Request → Bool)
    (before after : List CurrentTools.Protected.Driver.Request)
    {guard target : CurrentTools.Protected.Driver.Request} (failed : ok guard = false) (later : target ∉ before) :
    target ∉ run ok (before ++ guard :: after) := by
  induction before with
  | nil => simp [run, failed]
  | cons head tail ih =>
    obtain ⟨different, absent⟩ := List.ne_and_not_mem_of_not_mem_cons later
    cases passed : ok head <;> simp [run, passed, different, ih absent]

/-- Even with arbitrary responses to *all other* requests the early return
on a failed task assessment precludes the Main reader, Build and Publish. -/
theorem assessment_failed (a : Inventory ctx sources) (host : Host)
    (ok : CurrentTools.Protected.Driver.Request → Bool)
    (failed : ok (.assess (a.reading.job host)) = false) :
    let unit := a.reading.job host
    let trace := run ok (routeWith unit a.original.workers)
    .mainReport unit ∉ trace ∧ .build unit ∉ trace ∧ .publish ∉ trace := by
  let unit := a.reading.job host
  let prior := writes unit ++ [.prove unit, .packageReport unit]
  let rest := [CurrentTools.Protected.Driver.Request.mainReport unit, .libraryReports unit, .libraries (.same .afterProof) unit.libraries] ++
    compared unit .afterProof ++ [.build unit] ++ compared unit .afterBuild ++
    [.libraries (.same .afterBuild) unit.libraries, .publish]
  have ordered : routeWith unit a.original.workers = prior ++ .assess unit :: rest := by
    simp only [unit, prior, rest, task_route_exact, List.append_assoc, List.cons_append, List.nil_append]
  change .mainReport unit ∉ run ok (routeWith unit a.original.workers) ∧
    .build unit ∉ run ok (routeWith unit a.original.workers) ∧ .publish ∉ run ok (routeWith unit a.original.workers)
  rw [ordered]
  refine ⟨after_failed ok prior rest failed ?_, after_failed ok prior rest failed ?_,
    after_failed ok prior rest failed ?_⟩
  all_goals
    cases configured : unit.configuration <;> simp [prior, writes, packageFiles, configured]

variable {n : Nat} {Artifact : Type} {tools : Tools n Artifact} {artifact : Artifact}
  {output : Generated n} {workspace : Workspace} {steps : Nat}

/-- Each tool consumes the same job, and each policy gets the topology
passed to Compile. The observed library identities are a separate input,
as on the finite route. The effects of Publish itself are outside the trace. -/
def SatisfiedTask (tools : Tools n Artifact) (output : Generated n) (artifact : Artifact)
    (workspace : Workspace) (workers : Gate.Workers) (responses : Gate.TaskReports)
    (libraries : List (String × String)) : CurrentTools.Protected.Driver.Request → Prop
  | .author op file => workspace.author op file.1 = some file.2
  | .configuration op file => workspace.configuration op file.1 = some file.2
  | .libraries op files => workspace.libraries op = files
  | .writeProject file => workspace.project .initial file.1 = some file.2
  | .prove unit => workspace.project .afterProof unit.project.1 = some unit.project.2 ∧
      ∃ p g v, tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v
  | .packageReport unit => (responses.packageProof (Gate.packageInput unit workers)).usable = true
  | .assess unit => responses.assess (Gate.taskCall.inputs unit workers) = true
  | .mainReport unit => (responses.mainProof (Gate.mainInput unit workers (some false))).usable = true
  | .libraryReports unit => libraries = unit.libraries ∧ ∃ l, tools.verifyFixedLibrary unit l
  | .build unit => workspace.project .afterBuild unit.project.1 = some unit.project.2 ∧
      ∃ b, tools.build unit artifact b
  | .publish => True

def acceptsTask (tools : Tools n Artifact) (output : Generated n) (artifact : Artifact)
    (workspace : Workspace) (workers : Gate.Workers) (responses : Gate.TaskReports)
    (libraries : List (String × String)) (request : CurrentTools.Protected.Driver.Request) : Bool := by
  classical
  exact decide (SatisfiedTask tools output artifact workspace workers responses libraries request)

theorem task_requests_iff {r : OriginalPrefix ctx sources} {reading : Reading r n}
    (ran : Run tools host reading output artifact steps) (stable : Stable (reading.job host) workspace)
    (workers : Gate.Workers) (responses : Gate.TaskReports) (libraries : List (String × String)) :
    let unit := reading.job host
    let ok := acceptsTask tools output artifact workspace workers responses libraries
    .publish ∈ run ok (routeWith unit workers) ↔
      ReportsMatch responses unit workers ∧ libraries = unit.libraries := by
  let unit := reading.job host
  let ok := SatisfiedTask tools output artifact workspace workers responses libraries
  have selected : CurrentTools.Protected.mode unit.analysis = true := reading.mode
  have passed : ∀ request, acceptsTask tools output artifact workspace workers responses libraries request = true ↔
      ok request := by
    intro request
    classical
    exact decide_eq_true_iff
  dsimp only
  rw [task_route _ _ selected, publish_iff]
  simp only [passed]
  constructor
  · intro success
    have accepted : ∀ request ∈ reports unit, ok request := by
      intro request present
      apply success
      rw [route_exact]
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_append_right _ present
    simp only [reports, selected, ↓reduceIte, List.cons_append, List.nil_append, List.forall_mem_cons] at accepted
    exact ⟨⟨accepted.1, accepted.2.1, accepted.2.2.1⟩, accepted.2.2.2.1.1⟩
  · rintro ⟨⟨packageProof, assessed, mainProof⟩, observed⟩
    obtain ⟨p, g, v, l, b, parsed, generated, proved, librariesProved, built, _⟩ := ran.phases
    have packages (op : Access) : ∀ request ∈ packageFiles unit op, ok request := by
      intro request member
      rcases List.mem_append.mp member with source | config
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at source
        rcases source with rfl | rfl
        · exact stable.author op unit.specification (by simp [unit])
        · exact stable.author op unit.body (by simp [unit])
      · obtain ⟨file, present, rfl⟩ := List.mem_map.mp config
        exact stable.configuration op file (Option.mem_toList.mp present)
    have main (op : Access) : ok (.author op unit.main) := stable.author op unit.main (by simp [unit])
    have library (op : Access) : ok (.libraries op unit.libraries) := stable.libraries op
    have project : ok (.writeProject unit.project) := stable.project .initial
    have proof : ok (.prove unit) := ⟨stable.project .afterProof, p, g, v, parsed, generated, proved⟩
    have pkg : ok (.packageReport unit) := packageProof
    have assessment : ok (.assess unit) := assessed
    have mainReport : ok (.mainReport unit) := mainProof
    have libraryReports : ok (.libraryReports unit) := ⟨observed, l, librariesProved⟩
    have build : ok (.build unit) := ⟨stable.project .afterBuild, b, built⟩
    have publish : ok .publish := True.intro
    have empty : ∀ request ∈ ([] : List CurrentTools.Protected.Driver.Request), ok request := by simp
    change ∀ request ∈ route unit, ok request
    rw [route_exact]
    simp only [writes, reports, selected, ↓reduceIte, compared, List.forall_mem_append, List.forall_mem_cons,
      main, library, project, proof, pkg, assessment, mainReport, libraryReports, build, publish, true_and]
    repeat' first | exact empty | exact packages _ | constructor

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
