module

public import Silver.ProtectedDriverGate
public import Silver.StaticTaskReader
public meta import Silver.ProtectedToolLiterals

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

/-- Successful returns of the actual driver blocks. They will also be used
to reconstruct their complete Ada text, in order. -/
inductive Stage
  | packageFiles | mainFile | capture | project | prove | packageReport | assess | mainReport
  | libraryReports | proofPackage | proofMain | build | buildPackage | buildMain | buildLibraries | publish
  deriving DecidableEq

def stages : List Stage :=
  [.packageFiles, .mainFile, .capture, .project, .prove, .packageReport, .assess, .mainReport,
   .libraryReports, .proofPackage, .proofMain, .build, .buildPackage, .buildMain, .buildLibraries, .publish]

inductive Phase | initial | afterProof | afterBuild
inductive Access | write | same (phase : Phase)

inductive Request
  | author (op : Access) (file : String × Source)
  | configuration (op : Access) (file : String × String)
  | libraries (op : Access) (files : List (String × String))
  | writeProject (file : String × String)
  | prove (job : Job)
  | packageReport (job : Job)
  | assess (job : Job)
  | mainReport (job : Job)
  | libraryReports (job : Job)
  | build (job : Job)
  | publish

/-- Write_Package_Sources and Same_Package_Sources share the three
source arguments. Only protected packages enter their configuration arms. -/
def packageFiles (job : Job) (op : Access) : List Request :=
  [.author op job.specification, .author op job.body] ++
    job.configuration.toList.map (Request.configuration op)

/-- Erasing the guards retains the requests on a successful return.
The control flow and its rejection results are evaluated by Gate.Program.execute. -/
def Gate.Statement.requests (job : Job) : Gate.Statement → List Request
  | .assess call => [.assess (call.inputs job)]
  | .readProof => [.mainReport job]
  | .stopIf .. => []

def Stage.requests (job : Job) : Stage → List Request
  | .packageFiles => Driver.packageFiles job .write ++ Driver.packageFiles job (.same .initial)
  | .mainFile => [.author .write job.main, .author (.same .initial) job.main]
  | .capture => [.libraries .write job.libraries, .libraries (.same .initial) job.libraries]
  | .project => [.writeProject job.project]
  | .prove => [.prove job]
  | .packageReport => [.packageReport job]
  | .assess => if mode job.analysis then
      Gate.program.protectedBody.flatMap (Gate.Statement.requests job) else []
  | .mainReport => Gate.program.mainBody.flatMap (Gate.Statement.requests job)
  | .libraryReports => [.libraryReports job, .libraries (.same .afterProof) job.libraries]
  | .proofPackage => Driver.packageFiles job (.same .afterProof)
  | .proofMain => [.author (.same .afterProof) job.main]
  | .build => [.build job]
  | .buildPackage => Driver.packageFiles job (.same .afterBuild)
  | .buildMain => [.author (.same .afterBuild) job.main]
  | .buildLibraries => [.libraries (.same .afterBuild) job.libraries]
  | .publish => [.publish]

def route (job : Job) := stages.flatMap (Stage.requests job)

/-- The return-on-failure guards keep all subsequent calls, including Build
and Publish, unreachable after a failed check. The request to write the GPR
occurs once. Using its bytes at both tool calls requires the existing stable
private-workspace premise, not an extra file comparison in the driver. -/
def run (ok : Request → Bool) : List Request → List Request
  | [] => []
  | next :: rest => if ok next then next :: run ok rest else []

theorem run_iff (ok : Request → Bool) (requests : List Request) :
    run ok requests = requests ↔ ∀ request ∈ requests, ok request = true := by
  induction requests with
  | nil => simp [run]
  | cons next tail ih =>
    cases accepted : ok next <;> simp [run, accepted, ih]

def writes (job : Job) : List Request :=
  packageFiles job .write ++ packageFiles job (.same .initial) ++
  [.author .write job.main, .author (.same .initial) job.main,
   .libraries .write job.libraries, .libraries (.same .initial) job.libraries, .writeProject job.project]

def reports (job : Job) : List Request :=
  [.packageReport job] ++ (if mode job.analysis then [.assess job] else []) ++
    [.mainReport job, .libraryReports job]

def compared (job : Job) (phase : Phase) : List Request :=
  packageFiles job (.same phase) ++ [.author (.same phase) job.main]

theorem route_exact (job : Job) :
    route job =
      writes job ++ [.prove job] ++ reports job ++ [.libraries (.same .afterProof) job.libraries] ++
      compared job .afterProof ++ [.build job] ++ compared job .afterBuild ++
      [.libraries (.same .afterBuild) job.libraries, .publish] := by
  simp only [route, stages, List.flatMap_cons, List.flatMap_nil, Stage.requests, Gate.program,
    Gate.Statement.requests, Gate.assessCall_inputs, writes, reports, compared,
    List.append_assoc, List.cons_append, List.nil_append]

theorem protected_files (host : Host) {ctx sources} (reading : Reading ctx sources) (declared : Declared reading)
    (op : Access) :
    let unit := job host reading
    packageFiles unit op =
      [.author op unit.specification, .author op unit.body,
       .configuration op ("ravenscar.adc", configurationText)] := by
  simp only [packageFiles, (configuration_iff host reading).mpr declared]
  rfl

theorem ordinary_files (host : Host) {ctx sources} (reading : Reading ctx sources) (ordinary : ¬ Declared reading)
    (op : Access) :
    let unit := job host reading
    packageFiles unit op = [.author op unit.specification, .author op unit.body] := by
  have flag := Bool.eq_false_iff.mpr (fun selected => ordinary ((selected_iff reading).mp selected))
  simp only [packageFiles, job, select, flag, Bool.false_eq_true, ↓reduceIte]
  rfl

noncomputable section
namespace Gate

/-- The active prefix of the native topology. Its order is the package
declaration order. A task's completion, closing name, call operands and
resolved target accompany its declaration through Compile. -/
abbrev Workers := List Packages.ProtectedObjects.StaticTasks.Reader.Worker

inductive WorkerSource | empty | formal | inspected

def WorkerSource.eval (workers : Workers) : WorkerSource → Workers
  | .empty => []
  | .formal | .inspected => workers

def WorkerSource.render : WorkerSource → List Char
  | .empty => driver_chars% "Silver_Static_Tasks.Empty"
  | .formal => driver_chars% "Workers"
  | .inspected => driver_chars% "Tasks.Workers"

inductive CountTest | zero | positive

def CountTest.eval (workers : Workers) : CountTest → Bool
  | .zero => decide (workers.length = 0)
  | .positive => decide (workers.length > 0)

def CountTest.render (arg : WorkerSource) (test : CountTest) : List Char :=
  arg.render ++ match test with
    | .zero => driver_chars% ".Count = 0"
    | .positive => driver_chars% ".Count > 0"

theorem empty_test {workers : Workers} (present : workers ≠ []) :
    CountTest.zero.eval workers = false := by
  simp [CountTest.eval, present]

theorem positive_test {workers : Workers} (present : workers ≠ []) :
    CountTest.positive.eval workers = true :=
  decide_eq_true (List.length_pos_iff.mpr present)

structure Inspection where
  packageInfo : PackageBindings.Metadata
  workers : Workers

/-- Failure of Inspect_Tasks returns the default empty record. -/
def noTasks : Inspection := ⟨{}, []⟩

def Inspection.analysis (tasks : Inspection) : ApplicationAdmission.AnalysisResult :=
  {accepted := true, packageInfo := tasks.packageInfo}

inductive Command | check | compile | run
  deriving DecidableEq

inductive Dispatch
  | rejected
  | checked
  | compile (unit : Job) (workers : Workers) (runAfter : Bool)

inductive Arguments | finite | persistent

def Arguments.workers : Arguments → WorkerSource
  | .finite => .empty
  | .persistent => .inspected

def Arguments.analysis (finite : ApplicationAdmission.AnalysisResult) (tasks : Inspection) :
    Arguments → ApplicationAdmission.AnalysisResult
  | .finite => finite
  | .persistent => tasks.analysis

def Arguments.invoke (host : Host) (cmd : Command) (sources : ApplicationUnits.Bundle)
    (finite : ApplicationAdmission.AnalysisResult) (tasks : Inspection) (args : Arguments) : Dispatch :=
  if cmd = .check then .checked else
    .compile (select host sources (args.analysis finite tasks)) (args.workers.eval tasks.workers) (cmd == .run)

structure Selection where
  accepted : Arguments
  empty : CountTest
  fallback : Arguments

def selection : Selection := ⟨.finite, .zero, .persistent⟩

/-- The finite answer has priority. The second call is reached only
after the first analysis failed, with the *same* packed originals. -/
def Selection.dispatch (s : Selection) (host : Host) (cmd : Command) (sources : ApplicationUnits.Bundle)
    (finite : ApplicationAdmission.AnalysisResult) (tasks : Inspection) : Dispatch :=
  if finite.accepted then s.accepted.invoke host cmd sources finite tasks
  else if s.empty.eval tasks.workers then .rejected
  else s.fallback.invoke host cmd sources finite tasks

/-- Projection of Original_Application used by both Compile and Publish. -/
def Original (finite : ApplicationAdmission.AnalysisResult) (tasks : Inspection)
    (unit : Job) (workers : Workers) : Prop :=
  if CountTest.zero.eval workers then unit.analysis = finite
  else workers = tasks.workers ∧ unit.analysis = tasks.analysis

structure TaskInput where
  unit : Job
  workers : Workers
  directory : String
  stem : String

structure TaskCall where
  folder : String
  source : Operand ApplicationUnits.Bundle
  info : Operand PackageBindings.Metadata
  workers : WorkerSource

def taskCall : TaskCall := ⟨directory, .source, .info, .formal⟩

def TaskCall.inputs (call : TaskCall) (unit : Job) (workers : Workers) : TaskInput :=
  ⟨{unit with
      sources := call.source.eval unit
      analysis := {unit.analysis with packageInfo := call.info.eval unit}},
    call.workers.eval workers, call.folder, stem (packageName unit.sources unit.analysis.packageInfo)⟩

theorem taskCall_inputs (unit : Job) (workers : Workers) :
    taskCall.inputs unit workers =
      ⟨unit, workers, "obj/gnatprove", stem (packageName unit.sources unit.analysis.packageInfo)⟩ := rfl

theorem taskCall_stem (host : Host) (unit : Job) (workers : Workers) :
    let locals : Locals := ⟨host, packageName unit.sources unit.analysis.packageInfo, mode unit.analysis⟩
    stemArgument.eval locals = (taskCall.inputs unit workers).stem := rfl

/-- Compile derives both contexts from Analysis. The package and Main
deltas replace the empty topology before either policy runs. -/
structure ReportInput where
  unit : Job
  workers : Workers
  scope : Scope
  ceiling : Option Bool

def forPackage := Scope.packageUnit
def viewWorkers := WorkerSource.empty
def packageWorkers := WorkerSource.formal
def mainWorkers := WorkerSource.formal

def view (unit : Job) (scope : Scope) : ReportInput :=
  ⟨unit, viewWorkers.eval [], scope, initial.eval scope unit.analysis.packageInfo⟩

def packageInput (unit : Job) (workers : Workers) : ReportInput :=
  {view unit forPackage with workers := packageWorkers.eval workers}

def mainInput (unit : Job) (workers : Workers) (ceiling : Option Bool) : ReportInput :=
  {view unit forMain with workers := mainWorkers.eval workers, ceiling}

theorem package_input (unit : Job) (workers : Workers) :
    packageInput unit workers = ⟨unit, workers, .packageUnit, some false⟩ := by
  simp [packageInput, view, forPackage, initial, InitialCeiling.eval, packageWorkers, WorkerSource.eval]

theorem main_input (unit : Job) (workers : Workers) (ceiling : Option Bool) :
    mainInput unit workers ceiling = ⟨unit, workers, .main, ceiling⟩ := rfl

structure TaskReports where
  packageProof : ReportInput → Flags
  assess : TaskInput → Bool
  mainProof : ReportInput → Flags

def Flags.usable (f : Flags) := f.read && !f.tooLong && f.complete

/-- The typed arm owns the count selector, exact Assess arguments and
the destination and value of the success-only assignment. A false
assessment returns before the assignment and before Read_Proof. -/
structure TaskArm where
  enabled : CountTest
  call : TaskCall
  destination : ContextSlot
  value : Option Bool

def taskArm : TaskArm := ⟨.positive, taskCall, .main, some false⟩
def evidenceInitial := CountTest.zero
def evidenceFlag : List Char := driver_chars% "Task_Evidence_Complete"

def TaskArm.execute (arm : TaskArm) (p : Program) (unit : Job) (workers : Workers)
    (answer : Job → Option Bool) (reports : TaskReports) : Except Failure (Bool × Frame) :=
  let report := fun ceiling => reports.mainProof (mainInput unit workers ceiling)
  if arm.enabled.eval workers then
    let complete := reports.assess (arm.call.inputs unit workers)
    if !complete then .error .assessment
    else
      let start : Frame := {ceiling := initial.eval forMain unit.analysis.packageInfo}
      let assigned := arm.destination.store start arm.value
      (p.mainBody.foldlM (Statement.step p unit answer report) assigned).map (fun s => (complete, s))
  else
    (p.execute unit answer report).map (fun s => (evidenceInitial.eval workers, s))

theorem finite_gate (p : Program) (unit : Job) (answer : Job → Option Bool) (reports : TaskReports) :
    taskArm.execute p unit [] answer reports =
      (p.execute unit answer (fun c => reports.mainProof (mainInput unit [] c))).map (fun s => (true, s)) :=
  rfl

/-- Any finite receipt callback is ignored on the worker arm. On success
the returned Boolean is exactly the Task_Evidence_Complete precondition
of both Build and Publish. Read_Proof uses the assigned Main ceiling. -/
theorem task_gate {workers : Workers} (present : workers ≠ []) (unit : Job)
    (answer : Job → Option Bool) (reports : TaskReports) :
    taskArm.execute program unit workers answer reports =
      if reports.assess (taskCall.inputs unit workers) then
        let flags := reports.mainProof (mainInput unit workers (some false))
        if flags.usable then .ok (true, ⟨some false, some (some false), flags⟩)
        else .error .report
      else .error .assessment := by
  let report := fun c => reports.mainProof (mainInput unit workers c)
  have main :
      program.mainBody.foldlM (Statement.step program unit answer report) {ceiling := some false} =
        let flags := report (some false)
        if flags.usable then .ok ⟨some false, some (some false), flags⟩ else .error .report := by
    generalize val : report (some false) = f
    rcases f with ⟨r,t,c⟩
    cases r <;> cases t <;> cases c <;>
      simp [Flags.usable, program, List.foldlM, Statement.step, Condition.eval, Flag.load,
        reader_exact, val, Except.bind, bind, pure, Except.pure]
  dsimp only [report] at main
  simp only [TaskArm.execute, taskArm, positive_test present, ↓reduceIte, ContextSlot.store, main]
  cases reports.assess (taskCall.inputs unit workers)
  · rfl
  · cases (reports.mainProof (mainInput unit workers (some false))).usable <;> rfl

/-- Start at Read_Package_Proof. In particular a failed package read
cannot be hidden by a successful task assessment or Main report. -/
def TaskReports.throughMain (reports : TaskReports) (unit : Job) (workers : Workers)
    (answer : Job → Option Bool) : Except Failure (Bool × Frame) :=
  if (reports.packageProof (packageInput unit workers)).usable then
    taskArm.execute program unit workers answer reports
  else .error .report

end Gate

/-- The successful request trace records an assessment by job. The
worker argument selects which assessment interprets that request.
The remaining stages, original inputs and all comparisons are shared. -/
def Stage.requestsWith (unit : Job) (workers : Gate.Workers) : Stage → List Request
  | .assess =>
      if Gate.taskArm.enabled.eval workers then
        [.assess (Gate.taskArm.call.inputs unit workers).unit]
      else Stage.assess.requests unit
  | stage => stage.requests unit

def routeWith (unit : Job) (workers : Gate.Workers) :=
  stages.flatMap (Stage.requestsWith unit workers)

theorem finite_route (unit : Job) : routeWith unit [] = route unit := by
  have same : Stage.requestsWith unit [] = Stage.requests unit := by
    funext stage
    cases stage <;> rfl
  rw [routeWith, same, route]

theorem task_route (unit : Job) (workers : Gate.Workers) (selected : mode unit.analysis = true) :
    routeWith unit workers = route unit := by
  have same : Stage.requestsWith unit workers = Stage.requests unit := by
    funext stage
    cases stage <;> try rfl
    simp only [Stage.requestsWith, Stage.requests, selected, ↓reduceIte, Gate.program,
      List.flatMap_cons, List.flatMap_nil, Gate.Statement.requests, Gate.assessCall_inputs,
      List.append_nil]
    split <;> rfl
  rw [routeWith, same, route]

end
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
