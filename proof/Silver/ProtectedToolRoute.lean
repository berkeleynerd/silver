module

public import Silver.ProtectedDriverGate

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

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver
