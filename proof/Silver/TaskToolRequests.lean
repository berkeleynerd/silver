module

public import Silver.ProtectedToolWorkspace

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools.Protected.Driver

/-- These are exactly the two policy inputs and one independent assessment.
Main's ceiling is Not_Required only after the worker assessment succeeds.
The callback may fail at any of the three positions. -/
def ReportsMatch (responses : Gate.TaskReports) (unit : Job) (workers : Gate.Workers) : Prop :=
  (responses.packageProof (Gate.packageInput unit workers)).usable = true ∧
  responses.assess (Gate.taskCall.inputs unit workers) = true ∧
  (responses.mainProof (Gate.mainInput unit workers (some false))).usable = true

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

/-- The gates have the same order for each persistent application.
Only the job-indexed proof and build relations depend on the worker model. -/
structure Phases where
  proof : Job → Prop
  library : Job → Prop
  build : Job → Prop

/-- The successful task route contains exactly one assessment, between
the two reports, with the original comparisons on both sides of Build. -/
theorem Phases.task_route_exact (unit : Job) (workers : Gate.Workers)
    (selected : CurrentTools.Protected.mode unit.analysis = true) :
    routeWith unit workers =
      writes unit ++ [.prove unit, .packageReport unit, .assess unit, .mainReport unit,
        .libraryReports unit, .libraries (.same .afterProof) unit.libraries] ++
      compared unit .afterProof ++ [.build unit] ++ compared unit .afterBuild ++
      [.libraries (.same .afterBuild) unit.libraries, .publish] := by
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
theorem Phases.assessment_failed (unit : Job) (workers : Gate.Workers)
    (selected : CurrentTools.Protected.mode unit.analysis = true)
    (ok : CurrentTools.Protected.Driver.Request → Bool)
    (failed : ok (.assess unit) = false) :
    let trace := run ok (routeWith unit workers)
    .mainReport unit ∉ trace ∧ .build unit ∉ trace ∧ .publish ∉ trace := by
  let prior := writes unit ++ [.prove unit, .packageReport unit]
  let rest := [CurrentTools.Protected.Driver.Request.mainReport unit, .libraryReports unit, .libraries (.same .afterProof) unit.libraries] ++
    compared unit .afterProof ++ [.build unit] ++ compared unit .afterBuild ++
    [.libraries (.same .afterBuild) unit.libraries, .publish]
  have ordered : routeWith unit workers = prior ++ .assess unit :: rest := by
    simp only [prior, rest, task_route_exact unit workers selected, List.append_assoc, List.cons_append, List.nil_append]
  change .mainReport unit ∉ run ok (routeWith unit workers) ∧
    .build unit ∉ run ok (routeWith unit workers) ∧ .publish ∉ run ok (routeWith unit workers)
  rw [ordered]
  refine ⟨after_failed ok prior rest failed ?_, after_failed ok prior rest failed ?_,
    after_failed ok prior rest failed ?_⟩
  all_goals
    cases configured : unit.configuration <;> simp [prior, writes, packageFiles, configured]

/-- Each tool consumes the same job, and each policy gets the topology
passed to Compile. The observed library identities are a separate input,
as on the finite route. The effects of Publish itself are outside the trace. -/
def Phases.satisfied (phases : Phases)
    (workspace : Workspace) (workers : Gate.Workers) (responses : Gate.TaskReports)
    (libraries : List (String × String)) : CurrentTools.Protected.Driver.Request → Prop
  | .author op file => workspace.author op file.1 = some file.2
  | .configuration op file => workspace.configuration op file.1 = some file.2
  | .libraries op files => workspace.libraries op = files
  | .writeProject file => workspace.project .initial file.1 = some file.2
  | .prove unit => workspace.project .afterProof unit.project.1 = some unit.project.2 ∧
      phases.proof unit
  | .packageReport unit => (responses.packageProof (Gate.packageInput unit workers)).usable = true
  | .assess unit => responses.assess (Gate.taskCall.inputs unit workers) = true
  | .mainReport unit => (responses.mainProof (Gate.mainInput unit workers (some false))).usable = true
  | .libraryReports unit => libraries = unit.libraries ∧ phases.library unit
  | .build unit => workspace.project .afterBuild unit.project.1 = some unit.project.2 ∧
      phases.build unit
  | .publish => True

def Phases.accepts (phases : Phases)
    (workspace : Workspace) (workers : Gate.Workers) (responses : Gate.TaskReports)
    (libraries : List (String × String)) (request : CurrentTools.Protected.Driver.Request) : Bool := by
  classical
  exact decide (phases.satisfied workspace workers responses libraries request)

theorem Phases.requests_iff (phases : Phases) {unit : Job} {workspace : Workspace}
    (selected : CurrentTools.Protected.mode unit.analysis = true)
    (ran : phases.proof unit ∧ phases.library unit ∧ phases.build unit)
    (stable : Stable unit workspace)
    (workers : Gate.Workers) (responses : Gate.TaskReports) (libraries : List (String × String)) :
    .publish ∈ run (phases.accepts workspace workers responses libraries) (routeWith unit workers) ↔
      ReportsMatch responses unit workers ∧ libraries = unit.libraries := by
  let ok := phases.satisfied workspace workers responses libraries
  have passed : ∀ request, phases.accepts workspace workers responses libraries request = true ↔
      ok request := by
    intro request
    classical
    exact decide_eq_true_iff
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
    obtain ⟨proved, librariesProved, built⟩ := ran
    have packages (op : Access) : ∀ request ∈ packageFiles unit op, ok request := by
      intro request member
      rcases List.mem_append.mp member with source | config
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at source
        rcases source with rfl | rfl
        · exact stable.author op unit.specification (by simp)
        · exact stable.author op unit.body (by simp)
      · obtain ⟨file, present, rfl⟩ := List.mem_map.mp config
        exact stable.configuration op file (Option.mem_toList.mp present)
    have main (op : Access) : ok (.author op unit.main) := stable.author op unit.main (by simp)
    have library (op : Access) : ok (.libraries op unit.libraries) := stable.libraries op
    have project : ok (.writeProject unit.project) := stable.project .initial
    have proof : ok (.prove unit) := ⟨stable.project .afterProof, proved⟩
    have pkg : ok (.packageReport unit) := packageProof
    have assessment : ok (.assess unit) := assessed
    have mainReport : ok (.mainReport unit) := mainProof
    have libraryReports : ok (.libraryReports unit) := ⟨observed, librariesProved⟩
    have build : ok (.build unit) := ⟨stable.project .afterBuild, built⟩
    have publish : ok .publish := True.intro
    have empty : ∀ request ∈ ([] : List CurrentTools.Protected.Driver.Request), ok request := by simp
    change ∀ request ∈ route unit, ok request
    rw [route_exact]
    simp only [writes, reports, selected, ↓reduceIte, compared, List.forall_mem_append, List.forall_mem_cons,
      main, library, project, proof, pkg, assessment, mainReport, libraryReports, build, publish, true_and]
    repeat' first | exact empty | exact packages _ | constructor

end Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
