module

public import Silver.ScalarWorkerPolicyContext
public import Silver.ScalarWorkerPolicyRecords
public import Silver.ScalarWorkerPolicyAliLayout

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Inventory
open PackageBindings ApplicationUnits ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application CurrentTools.Protected
open CurrentTools.Protected.Driver

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources) (host : Host)

open Classical in
def verdict (q : Gate.ReportInput) (rows : Report.Records) : Bool :=
  if Report.Active a.reportSource a.reportSites q then
    rows.read a.reportSource (TaskReports.source q) (TaskReports.owns q)
  else false

def packageVerdict (rows : Report.Records) := a.verdict (a.packageInput host) rows
def mainVerdict (rows : Report.Records) := a.verdict (a.mainInput host) rows

theorem package_iff (rows : Report.Records) :
    a.packageVerdict host rows = true ↔
      Report.Faithful a.reportSource (metadataText (sources.pool.take sources.used)) true rows := by
  rw [packageVerdict, verdict, ite_eq_left (a.package_valid host)]
  exact Report.Records.read_iff _ _ true _ a.different

theorem main_iff (rows : Report.Records) :
    a.mainVerdict host rows = true ↔
      Report.Faithful a.reportSource (metadataText (sources.pool.take sources.used)) false rows := by
  rw [mainVerdict, verdict, ite_eq_left (a.main_valid host)]
  exact Report.Records.read_iff _ _ false _ a.different

def taskInput := Gate.taskCall.inputs (a.job host) a.reportWorkers

open Classical in
def assessment (files : Ali.Files) : Bool :=
  if Report.Bound a.reportSource a.reportSites (a.packageInput host) then
    Report.Graph.assess (a.job host) a.reportSource (a.taskInput host).stem files
  else false

theorem assess_iff (files : Ali.Files) {mainRows libraryRows : List Ali.Line}
    (main : Ali.Layout files.main mainRows) (library : Ali.Layout files.packageFinal libraryRows) :
    a.assessment host files = true ↔ Report.Graph.Faithful (a.job host) a.reportSource
      (a.taskInput host).stem files mainRows libraryRows := by
  rw [assessment, ite_eq_left (a.evidence_valid host)]
  exact Report.Graph.assess_iff _ _ _ _ main library

theorem capacities : Ali.Capacities (a.job host) := by
  refine ⟨a.final, ?_, ?_, ?_, Nat.zero_le _, Nat.zero_le _⟩
  · simp only [Ali.unitName, packageName, String.toList_ofList, List.length_map,
      ApplicationUnits.Native.SourceValue.slice, text, List.length_take, List.length_drop,
      job, select]
    have used := a.original.valid.1.2.1
    omega
  · simp only [Ali.stem, String.length_toList, stem]
    split
    · exact Nat.le_trans (by assumption) (show 64 ≤ maxSourceLength by decide)
    · decide
  · change a.original.finalInfo.routines.length ≤ maxRoutines
    rw [a.report_signatures.count]
    decide

/-- Path validation and the position of each file in the two calls use
the common task program. A failed open, invalid path or absent phase
leaves no success branch. -/
def readFiles (validPath : String → Bool) (lookup : String → Option Ali.Bytes) : Bool :=
  let q := a.taskInput host
  if Graph.program.enabled q validPath then
    match Graph.openFiles q lookup with
    | none => false
    | some files => a.assessment host files
  else false

theorem read_files_iff (validPath : String → Bool) (lookup : String → Option Ali.Bytes)
    (paths : Graph.Paths (a.taskInput host) validPath)
    {files : Ali.Files} (opened : Graph.openFiles (a.taskInput host) lookup = some files)
    {mainRows libraryRows : List Ali.Line}
    (main : Ali.Layout files.main mainRows) (library : Ali.Layout files.packageFinal libraryRows) :
    a.readFiles host validPath lookup = true ↔ Report.Graph.Faithful (a.job host) a.reportSource
      (a.taskInput host).stem files mainRows libraryRows := by
  have enabled : Graph.program.enabled (a.taskInput host) validPath = true :=
    Graph.enabled paths (a.capacities host)
  simp only [readFiles, enabled, ↓reduceIte, opened]
  exact a.assess_iff host files main library

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Inventory
