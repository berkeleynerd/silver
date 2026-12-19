module

public import Silver.StaticTaskReportGuards
public import Silver.ScalarWorkerPolicyWorker
public import Silver.ScalarWorkerPipeline

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open PackageBindings ApplicationUnits ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools.Protected.Driver

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Report
open TaskReports

/-- The actual report context contains the original topology as well
as both sets of private offsets. Main keeps the topology but none of
the package's signature pool. -/
structure Active (s : Source) (sites : Bool → Sites) (q : Gate.ReportInput) : Prop where
  metadata : q.unit.analysis.packageInfo = s.info
  workers : q.workers = [s.first,s.second]
  common : Bounds.every (Bounds.Valid.run Bounds.report.worker q)
    (Bounds.report.active.filter Bounds.Valid.shared)
  selected : hasScalar q.workers.length q.unit.analysis.packageInfo.protectedRoutineCount = true
  count : s.info.routines.length = 4
  different : s.first.target ≠ s.second.target
  kind : (s.info.routineAt 4).kind = .function
  body : inUnit ⟨(s.info.routineAt 4).bodyFirst, (s.info.routineAt 4).bodyAfter⟩
    (s.info.units .packageBody) = true
  before : (s.info.routineAt 4).specName.after ≤ s.first.declaration.first ∧
    (s.info.routineAt 4).bodyAfter ≤ s.first.completion.first
  actions : ∀ i, 1 ≤ i → i ≤ 3 → (s.info.routineAt i).kind = .procedure ∧
    explicit s.info i = decide (i = 2)
  effects : ∀ i, 1 ≤ i → i ≤ 4 →
    let row := s.info.routineAt i
    row.acquiresProtected = false ∧ row.effectSummary.transitiveUses.mayOutput = false ∧
    row.directCallees = emptyRoutineSet
  spans : ∀ first, Native.validSites (source q) s.info (s.task first) (sites first) = true
  views : Views (source q) s.info s.first (owns q) (functions q) (procedures q)

structure Bound (s : Source) (sites : Bool → Sites) (q : Gate.ReportInput) : Prop where
  complete : completeMetadata (source q) s.info = true
  main : hasMainDeclaration (source q) s.info = true
  empty : s.info.exports.length = 0
  count : s.info.parameters.length = 3
  states : 0 < s.info.states.length
  two : q.workers.length = 2
  reads : (s.info.routineAt 4).mayRead = emptyStateSet
  writes : (s.info.routineAt 4).mayWrite = emptyStateSet
  active : Active s sites q

end Report

namespace Admission.Inventory
open TaskReports
variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources) (host : Host)

def reportSites (first : Bool) := Report.sites (a.raw first).scalar

def packageInput := Gate.packageInput (a.job host) a.reportWorkers
def mainInput := Gate.mainInput (a.job host) a.reportWorkers (some false)

private theorem common (q : Gate.ReportInput) (unit : q.unit = a.job host)
    (workers : q.workers = a.reportWorkers) (ceiling : q.ceiling = some false)
    (loaded : TaskReports.loaded q = false) (uses : TaskReports.direct q = {})
    (owner : ownerUses q = {}) :
    Bounds.every (Bounds.Valid.run Bounds.report.worker q)
      (Bounds.report.active.filter Bounds.Valid.shared) := by
  have metadata : q.unit.analysis.packageInfo = a.original.finalInfo := by rw [unit]; rfl
  have text : source q = metadataText (sources.pool.take sources.used) := by rw [source, unit]; rfl
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ceiling, loaded, uses, owner, ?_, ?_, trivial⟩
  · rw [unit]; rfl
  · rw [metadata]; exact a.report_context.2.2.1
  · change q.unit.analysis.packageInfo.protectedStateCount = q.unit.analysis.packageInfo.states.length
    rw [metadata]; exact a.report_signatures.states.symm
  · change q.unit.analysis.packageInfo.mainAcquiresProtected = false
    rw [metadata]; exact a.prefix.main_empty.2.2
  · change q.unit.analysis.packageInfo.mainDirectCallees = emptyRoutineSet
    rw [metadata]; exact a.prefix.main_empty.2.1
  · intro w member
    apply (Bounds.valid_worker_iff ..).mpr
    rw [metadata, text]
    rw [workers] at member
    exact a.valid_workers _ member
  · intro u v pair
    rw [workers, a.report_pair] at pair
    cases pair
    rw [text]
    exact ⟨a.report_sequence.1, a.report_sequence.2.1, a.report_sequence.2.2, trivial⟩

private theorem active (q : Gate.ReportInput) (unit : q.unit = a.job host)
    (workers : q.workers = a.reportWorkers) (ceiling : q.ceiling = some false)
    (loaded : TaskReports.loaded q = false) (uses : TaskReports.direct q = {})
    (owner : ownerUses q = {}) (views : Report.Views (source q) a.reportSource.info
      a.reportSource.first (owns q) (functions q) (procedures q)) :
    Report.Active a.reportSource a.reportSites q := by
  have metadata : q.unit.analysis.packageInfo = a.original.finalInfo := by rw [unit]; rfl
  have text : source q = metadataText (sources.pool.take sources.used) := by rw [source, unit]; rfl
  have sig := a.report_signatures
  refine ⟨metadata, workers.trans a.report_pair, a.common host q unit workers ceiling loaded uses owner,
    ?_, sig.count, ?_, sig.fn, ?_, a.helper_before _ (a.original_member true), ?_, ?_, ?_, views⟩
  · rw [workers, a.report_pair, metadata, sig.actions]
    rfl
  · have roles := a.original_roles
    change (a.raw true).target ≠ (a.raw false).target
    cases h : a.workerFirst <;> rw [h] at roles <;>
      simp only [Bool.not_true, Bool.not_false] at roles <;> omega
  · change inUnit _ (a.original.finalInfo.units .packageBody) = true
    rw [a.layout]
    exact (a.routine_span 4 (by decide) (by decide)).body
  · exact fun i pos hi => ⟨sig.procedure i pos hi, sig.output i pos hi⟩
  · intro i pos hi
    obtain ⟨free, quiet, empty⟩ := a.summary i pos hi
    refine ⟨free, ?_, empty⟩
    exact congrArg (fun e => e.transitiveUses.mayOutput) quiet
  · intro first
    rw [text]
    by_cases computing : first = a.workerFirst
    · rw [computing]
      exact a.valid_sites.1
    · have feed : first = !a.workerFirst := by
        cases first <;> cases h : a.workerFirst <;> simp_all only [Bool.not_true, Bool.not_false,
          not_true_eq_false]
      rw [feed]
      exact a.valid_sites.2

theorem package_valid : Report.Active a.reportSource a.reportSites (a.packageInput host) :=
  a.active host _ rfl rfl rfl a.report_context.2.1 a.report_context.1 rfl a.report_views

theorem main_valid : Report.Active a.reportSource a.reportSites (a.mainInput host) :=
  a.active host _ rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩

theorem evidence_valid : Report.Bound a.reportSource a.reportSites (a.packageInput host) := by
  have checked := a.original.checked
  simp only [actions, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, reads⟩, writes⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := checked
  refine ⟨a.final, a.main, ?_, a.report_signatures.pool, a.report_context.2.2.2, ?_,
    reads, writes, a.package_valid host⟩
  · exact congrArg List.length a.report_signatures.empty
  · change a.reportWorkers.length = 2
    rw [a.report_pair]
    rfl

end Admission.Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers
