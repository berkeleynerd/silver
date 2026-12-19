module

public import Silver.ScalarWorkerDriver
public import Silver.ScalarWorkerPolicyPipeline

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
open ApplicationUnits PackageBindings ApplicationPackageNames
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools (Context)
open CurrentTools.Protected
open CurrentTools.Protected.Driver
open StaticTasks
open StaticTasks.Tool.Driver (ReportsMatch)

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

variable {ctx : Context} {sources : Bundle} {host : Host} {a : Inventory ctx sources}

/-- The shared JSON reader supplies the common status, entity, header
and message decoding. The additional scalar checks consume the original
record occurrences, without sorting or dropping repeated locations. -/
structure Decoded where
  readable : Bool
  tooLong : Bool
  common : Bool
  rows : Report.Records

def Decoded.available (r : Decoded) : Prop :=
  r.readable = true ∧ r.tooLong = false ∧ r.common = true

def Decoded.flags (r : Decoded) (verdict : Bool) : Gate.Flags :=
  ⟨r.readable, r.tooLong, r.common && verdict⟩

theorem Decoded.usable (r : Decoded) (verdict : Bool) :
    (r.flags verdict).usable = true ↔ r.available ∧ verdict = true := by
  simp only [Gate.Flags.usable, flags, available, Bool.and_eq_true, Bool.not_eq_true', and_assoc]

/-- Each arithmetic work order retains its original coordinate and the
normalized obligation and ordinal that the proof invocation consumed. -/
structure Order where
  key : Report.Check
  obligation : Predicate.Check × Nat

structure Observation where
  report : String → Gate.ReportInput → Decoded
  validPath : String → Bool
  lookup : String → Option Ali.Bytes
  libraries : List (String × String)
  orders : List Order
  sarif : List Report.Check

namespace Observation
variable (o : Observation) (host : Host) (a : Inventory ctx sources)

def library := o.report (packageReportPath (a.job host)) (a.packageInput host)
def main := o.report mainReportPath (a.mainInput host)

def flags (a : Inventory ctx sources) (path : String) (q : Gate.ReportInput) : Gate.Flags :=
  let r := o.report path q
  r.flags (a.verdict q r.rows)

open Classical in
def responses : Gate.TaskReports where
  packageProof q := o.flags a (packageReportPath q.unit) q
  assess q := if q = a.taskInput host then a.readFiles host o.validPath o.lookup else false
  mainProof q := o.flags a mainReportPath q

def printed (owns : Bool) (r : Decoded) : Prop :=
  r.available ∧ Report.Faithful a.reportSource (metadataText (sources.pool.take sources.used)) owns r.rows

/-- Physical layout identifies the streams but makes no claim about
the graph, checksum, release, byte equality across phases or reports. -/
structure Layout where
  paths : Graph.Paths (a.taskInput host) o.validPath
  files : Ali.Files
  seen : ∀ f : Graph.File, o.lookup (f.path (a.taskInput host)) = some (f.read files)
  mainRows : List Ali.Line
  libraryRows : List Ali.Line
  mainLayout : Ali.Layout files.main mainRows
  libraryLayout : Ali.Layout files.packageFinal libraryRows

def consistent (layout : o.Layout host a) : Prop :=
  printed a true (o.library host a) ∧
  Report.Graph.Faithful (a.job host) a.reportSource (a.taskInput host).stem layout.files
    layout.mainRows layout.libraryRows ∧ printed a false (o.main host a)

theorem matches_iff (layout : o.Layout host a) :
    ReportsMatch (o.responses host a) (a.job host) a.topology.shared.workers ↔
      o.consistent host a layout := by
  have opened : Graph.openFiles (a.taskInput host) o.lookup = some layout.files := by
    rw [Graph.openFiles, layout.seen .main, layout.seen .mainPhase, layout.seen .library,
      layout.seen .libraryPhase]
    rfl
  have assessed : (o.responses host a).assess (a.taskInput host) =
      a.readFiles host o.validPath o.lookup := by simp only [responses, ↓reduceIte]
  change ((o.library host a).flags (a.packageVerdict host (o.library host a).rows)).usable = true ∧
    (o.responses host a).assess (a.taskInput host) = true ∧
    ((o.main host a).flags (a.mainVerdict host (o.main host a).rows)).usable = true ↔ _
  rw [Decoded.usable, a.package_iff, assessed,
    a.read_files_iff host _ _ layout.paths opened layout.mainLayout layout.libraryLayout,
    Decoded.usable, a.main_iff]
  rfl

theorem missing (absent : Graph.openFiles (a.taskInput host) o.lookup = none) :
    (o.responses host a).assess (a.taskInput host) = false := by
  simp only [responses, ↓reduceIte, Inventory.readFiles, absent]
  split <;> rfl

/-- This is the separate comparison against Why and SARIF. The native
reader sees SPARK and the ALIs. It cannot by itself establish that a
producer emitted every required work order. -/
structure Reconciled (output : Generated) : Prop where
  generated : (o.orders.map Order.obligation).Perm output.scalar
  checks : Report.Audited a.reportSource (o.library host a).rows.arithmetic
    (o.orders.map Order.key) o.sarif

end Observation

variable {Artifact : Type} {tools : Tools Artifact} {workspace : Workspace}
  {output : Generated} {artifact : Artifact} {steps : Nat}

/-- Even when all tools complete, a failed physical report or stale
runtime library observation prevents the request to publish. -/
theorem publication_iff (ran : Run tools host a output artifact steps)
    (stable : Stable (a.job host) workspace) (o : Observation) (layout : o.Layout host a) :
    let unit := a.job host
    let workers := a.topology.shared.workers
    let ok := (phases tools output artifact).accepts workspace workers (o.responses host a) o.libraries
    .publish ∈ run ok (routeWith unit workers) ↔
      o.consistent host a layout ∧ o.libraries = unit.libraries := by
  exact (requests_iff ran stable _ _).trans (and_congr_left' (o.matches_iff host a layout))

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
