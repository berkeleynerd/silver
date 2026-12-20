module

public import Silver.ProtectedToolDriver
public import Silver.LocalInputPolicyAudit

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive
open Silver.LocalInput

/-- These are observations of the successful blocks of Compile. Main's
evidence and all library evidence refer to the same prepared job. -/
inductive Request
  | author (op : Access) (file : String × Source)
  | libraries (op : Access) (files : List (String × String))
  | writeProject (file : String × String)
  | prove (job : Job)
  | mainReport (job : Job)
  | libraryReports (job : Job)
  | build (job : Job)
  | publish

def mainRequests (job : Job) : Gate.Statement → List Request
  | .readProof => [.mainReport job]
  | .assess .. | .stopIf .. => []

def requests (job : Job) : Stage → List Request
  | .packageFiles | .packageReport | .assess | .proofPackage | .buildPackage => []
  | .mainFile => [.author .write job.main, .author (.same .initial) job.main]
  | .capture => [.libraries .write job.libraries, .libraries (.same .initial) job.libraries]
  | .project => [.writeProject job.project]
  | .prove => [.prove job]
  | .mainReport => Gate.program.mainBody.flatMap (mainRequests job)
  | .libraryReports => [.libraryReports job, .libraries (.same .afterProof) job.libraries]
  | .proofMain => [.author (.same .afterProof) job.main]
  | .build => [.build job]
  | .buildMain => [.author (.same .afterBuild) job.main]
  | .buildLibraries => [.libraries (.same .afterBuild) job.libraries]
  | .publish => [.publish]

def trace (job : Job) : List Request := stages.flatMap (requests job)

theorem trace_exact (job : Job) :
    trace job = [.author .write job.main, .author (.same .initial) job.main,
      .libraries .write job.libraries, .libraries (.same .initial) job.libraries,
      .writeProject job.project, .prove job, .mainReport job, .libraryReports job,
      .libraries (.same .afterProof) job.libraries, .author (.same .afterProof) job.main,
      .build job, .author (.same .afterBuild) job.main,
      .libraries (.same .afterBuild) job.libraries, .publish] := by
  rfl

def succeeded (ok : Request → Bool) : List Request → List Request
  | [] => []
  | first :: rest => if ok first then first :: succeeded ok rest else []

theorem succeeds_iff (ok : Request → Bool) (rs : List Request) :
    succeeded ok rs = rs ↔ ∀ r ∈ rs, ok r = true := by
  induction rs with
  | nil => simp [succeeded]
  | cons r rest ih =>
    cases enabled : ok r <;> simp [succeeded, enabled, ih]

/-- A failed comparison or report check prevents publication even if
every later request would have succeeded. -/
theorem publish_iff (ok : Request → Bool) (job : Job) :
    .publish ∈ succeeded ok (trace job) ↔ ∀ r ∈ trace job, ok r = true := by
  have tail (rs : List Request) (clean : Request.publish ∉ rs) :
      .publish ∈ succeeded ok (rs ++ [.publish]) ↔ ∀ r ∈ rs ++ [.publish], ok r = true := by
    induction rs with
    | nil => cases accepted : ok .publish <;> simp [succeeded, accepted]
    | cons r rest ih =>
      simp only [List.mem_cons, not_or] at clean
      cases accepted : ok r <;> simp [succeeded, accepted, clean.1, ih clean.2]
  rw [trace_exact]
  exact tail [.author .write job.main, .author (.same .initial) job.main,
      .libraries .write job.libraries, .libraries (.same .initial) job.libraries,
      .writeProject job.project, .prove job, .mainReport job, .libraryReports job,
      .libraries (.same .afterProof) job.libraries, .author (.same .afterProof) job.main,
      .build job, .author (.same .afterBuild) job.main,
      .libraries (.same .afterBuild) job.libraries] (by simp)

/-- Read and reply may disappear independently from the producer's
dependency claims. All admissible combinations use the same job flag.
Producer completeness and provenance are external to this normalization. -/
def Credit (unit : Job) : Prop :=
  ∀ (v : Policy.View) flowEmpty proofEmpty, (v.reply = true → unit.replies = true) →
    (Policy.Job.main v).live (Policy.needs flowEmpty proofEmpty) →
    Policy.Report unit.replies v (Policy.needs flowEmpty proofEmpty)

theorem credit (unit : Job) : Credit unit :=
  fun v _ _ allowed live => Policy.report _ v _ allowed live

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver.Interactive
