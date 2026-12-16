module

public import Silver.StaticTaskPolicySource
public import Silver.StaticTaskBoundSource
public import Silver.StaticTaskWidths
public import Silver.ProtectedToolNative
public import Silver.StaticTaskGraphSource

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools (Context)
open CurrentTools.Protected.Ali (Files)
open CurrentTools.Protected.Driver
open Policy
open Classical

/-- These are exactly the two policy inputs and one independent assessment.
Main's ceiling is Not_Required only after the worker assessment succeeds.
The callback may fail at any of the three positions. -/
def ReportsMatch (responses : Gate.TaskReports) (unit : Job) (workers : Gate.Workers) : Prop :=
  (responses.packageProof (Gate.packageInput unit workers)).usable = true ∧
  responses.assess (Gate.taskCall.inputs unit workers) = true ∧
  (responses.mainProof (Gate.mainInput unit workers (some false))).usable = true

/-- Normalized application evidence at the native raw/string policy
boundary. All names here are ordinals after checking the original name
and site. The proof concerns the projection only. The separate native
application policy checks all common records, profile, coverage, sites,
messages, suppression, scalar results and permitted eliminations. -/
structure Projection where
  readable : Bool
  tooLong : Bool
  flow : List Diagnostic
  entries : List Entry
  rows : List Row

def Projection.column (p : Projection) : (f : Dispatch.Field) → f.value
  | .flow => p.flow
  | .proof => p.rows
  | .assumptions => p.entries

def Projection.claims (p : Projection) (owns : Bool) (input : Gate.ReportInput) : Prop :=
  Accepted owns input.workers input.unit.analysis.packageInfo.protectedRoutineCount (warned p.flow) p.entries

def Projection.flags (p : Projection) (owns : Bool) (input : Gate.ReportInput) : Gate.Flags :=
  ⟨p.readable, p.tooLong, decide (Bounds.report.run input) &&
    (p.column Dispatch.diagnosticField).all (inScope owns input.unit.analysis.packageInfo.protectedRoutineCount) &&
    checks owns input.workers (p.column Dispatch.workerField) &&
    Dispatch.visit owns input.workers input.unit.analysis.packageInfo.protectedRoutineCount
      (p.column Dispatch.diagnosticField) (p.column Dispatch.claimField) []⟩

/-- The shared JSON and scalar policy is checked separately by SPARK.
These projections use only audited records. Report and ALI observations
are indexed by their physical job paths. A missing or unreadable input
is never reconstructed from the inventory. -/
structure Observation where
  report : String → Gate.ReportInput → Projection
  validPath : String → Bool
  lookup : String → Option CurrentTools.Protected.Ali.Bytes
  libraries : List (String × String)

def boundInput (q : Gate.TaskInput) : Prop :=
  Bounds.evidence.run (CurrentTools.Protected.text q.unit.sources) q.unit.analysis.packageInfo q.workers

def Observation.responses (o : Observation) : Gate.TaskReports where
  packageProof q := (o.report (packageReportPath q.unit) q).flags true q
  assess q := Graph.program.execute q (decide (boundInput q)) o.validPath (Graph.openFiles q o.lookup)
  mainProof q := (o.report mainReportPath q).flags false q

variable {unit : Job} {ws : Gate.Workers} {o : Observation}

structure Printed (p : Projection) (input : Gate.ReportInput) (owns : Bool) : Prop where
  io : p.readable = true
  bounded : p.tooLong = false
  advisories : ∀ d ∈ p.flow, inScope owns input.unit.analysis.packageInfo.protectedRoutineCount d = true
  valid : ∀ row ∈ p.rows, row.valid input.workers = true
  main : owns = false → p.rows = []
  pairs : owns = true → ∀ i : Fin input.workers.length, ∀ rule,
    (p.rows.filter (pair i.val rule)).length = 1
  distinct : (p.entries.map Entry.claim).Nodup
  census : ∀ c, c ∈ p.entries.map Entry.claim ↔
    required owns input.unit.analysis.packageInfo.protectedRoutineCount
      input.workers.length (warned p.flow) c = true
  edges : ∀ e ∈ p.entries, e.premises.Perm (assumptions input.workers e.claim)

theorem Printed.usable {p q owns} (faithful : Printed p q owns) (context : ValidReport q)
    (domain : Counts q.unit.analysis.packageInfo.protectedRoutineCount q.workers.length) :
    (p.flags owns q).usable = true := by
  have seen : p.claims owns q := ⟨faithful.distinct, faithful.census, faithful.edges⟩
  have selected : checks owns q.workers p.rows = true := by
    cases owns with
    | false => rw [faithful.main rfl]; rfl
    | true => exact Policy.complete faithful.valid (faithful.pairs rfl)
  have verified := (Dispatch.visit_iff domain).mpr seen
  have flow := List.all_eq_true.mpr faithful.advisories
  have checksPassed := (Bounds.report_iff q).mpr context
  simp only [Gate.Flags.usable, Projection.flags, Projection.column,
    Dispatch.diagnosticField, Dispatch.claimField, Dispatch.workerField, faithful.io, faithful.bounded, decide_eq_true checksPassed,
    flow, selected, verified, Bool.not_false, Bool.and_self]

/-- Source- and job-specific producer assumptions. In particular the
phase streams need not be assumed to pass a Silver assessment. -/
structure Evidence (o : Observation) (unit : Job) (ws : Gate.Workers) where
  packageReport : Printed (o.report (packageReportPath unit) (Gate.packageInput unit ws))
    (Gate.packageInput unit ws) true
  mainReport : Printed (o.report mainReportPath (Gate.mainInput unit ws (some false)))
    (Gate.mainInput unit ws (some false)) false
  runtime : o.libraries = unit.libraries
  paths : Graph.Paths (Gate.taskCall.inputs unit ws) o.validPath
  files : Files
  observed : ∀ f : Graph.File,
    o.lookup (f.path (Gate.taskCall.inputs unit ws)) = some (f.read files)
  main : CurrentTools.Protected.Ali.Document
  library : CurrentTools.Protected.Ali.Document
  mainLayout : Graph.Printed unit ws true files.main files.mainPhaseOne main
  packageLayout : Graph.Printed unit ws false files.packageFinal files.packagePhaseOne library
  checksum : main.hash = library.hash
  release : main.release = library.release
  distinct : ∀ m, Graph.Identified unit ws m

variable {ctx : Context} {sources : ApplicationUnits.Bundle}
    {a : Inventory ctx sources} {host : Host} {bounded : sources.Representable}

open CurrentTools.Protected.Ali CurrentTools.Protected PackageBindings in
theorem job_capacity (host : Host) (a : Inventory ctx sources) :
    Capacities (a.reading.job host) := by
  refine ⟨a.final, ?_, ?_, a.original.typed.2.2.2.2.2.1, ?_, ?_⟩
  · simp only [unitName, packageName, String.toList_ofList, List.length_map,
      ApplicationUnits.Native.SourceValue.slice, text, List.length_take, List.length_drop,
      Reading.job, select]
    have used := a.original.valid.1.2.1
    omega
  · simp only [CurrentTools.Protected.Ali.stem, String.length_toList, CurrentTools.Protected.Driver.stem]
    split
    · exact Nat.le_trans (by assumption) (show 64 ≤ maxSourceLength by decide)
    · decide
  · exact Nat.zero_le _
  · exact Nat.zero_le _

/-- Name lengths, pre-file inventory validation and the layout of both
report inputs follow from inspection. GNAT supplies no such success bits. -/
theorem report_match (admitted : inspect ctx sources bounded = some a)
    (e : Evidence o (a.reading.job host) a.original.workers) :
    ReportsMatch o.responses (a.reading.job host) a.original.workers := by
  have domain : Counts a.original.finalInfo.protectedRoutineCount a.original.workers.length := by
    rw [← a.bound.routines]
    have count := a.count
    exact ⟨a.bound.positive, a.bound.bounded, by omega⟩
  refine ⟨e.packageReport.usable (a.package_valid host admitted) (by rw [Gate.package_input]; exact domain),
    ?_, e.mainReport.usable (a.main_valid host) (by rw [Gate.main_input]; exact domain)⟩
  have bound : boundInput (Gate.taskCall.inputs (a.reading.job host) a.original.workers) :=
    (Bounds.evidence_iff _ _ _).mpr a.bound
  have capacity := job_capacity host a
  have widths := Graph.widths capacity a.bound_worker (a.bound.routines ▸ a.bound.bounded)
  dsimp only [Observation.responses]
  rw [decide_eq_true bound, Graph.calls_at_paths _ _ _ _ _ e.observed e.paths
    e.mainLayout e.packageLayout capacity widths e.distinct]
  exact Graph.matched e.mainLayout e.packageLayout capacity
    widths e.distinct e.checksum e.release

/-- The active task rows select the physical pair of indices used by
Direct_Target. In particular a second worker may also use action one. -/
def SelectedTarget (ws : Gate.Workers) (i : Fin ws.length) : Prop :=
  let caller := Owner.worker (i.val + 1)
  let callee := Owner.action (ws.get i).target
  let k := Slot.worker.resolve caller callee
  let t := Slot.action.resolve caller callee
  k ≤ ws.length ∧ ∃ w, ws[k - 1]? = some w ∧ w.target = t

theorem selected_target {q : Gate.ReportInput} (valid : ValidReport q)
    (domain : Counts q.unit.analysis.packageInfo.protectedRoutineCount q.workers.length)
    (i : Fin q.workers.length) : SelectedTarget q.workers i := by
  obtain ⟨positive, bounded, top⟩ := domain
  have active := valid.resolve_left (by omega)
  have worker := active.workers _ (List.get_mem q.workers i)
  have lo := worker.positive
  have hi := worker.bounded
  have caller : i.val + 1 = 1 ∨ i.val + 1 = 2 := by omega
  have callee : (q.workers.get i).target = 1 ∨ (q.workers.get i).target = 2 := by omega
  exact ((native_direct q.workers _ _ true caller callee).mp
    ((direct_iff i _).mpr rfl)).2

theorem inventory_target (host : Host) (admitted : inspect ctx sources bounded = some a)
    (i : Fin a.original.workers.length) : SelectedTarget a.original.workers i := by
  have valid := a.package_valid host admitted
  rw [Gate.package_input] at valid
  apply selected_target valid _ i
  change Counts a.original.finalInfo.protectedRoutineCount a.original.workers.length
  rw [← a.bound.routines]
  have count := a.count
  exact ⟨a.bound.positive, a.bound.bounded, by omega⟩

theorem assessed_worker (ok : ReportsMatch o.responses unit ws) (i : Fin ws.length) (rule : Rule) :
    let p := o.report (packageReportPath unit) (Gate.packageInput unit ws)
    (p.rows.filter (pair i.val rule)).length = 1 := by
  have good := ok.1
  simp only [Observation.responses, Gate.Flags.usable, Projection.flags, Projection.column,
    Dispatch.diagnosticField, Dispatch.claimField, Dispatch.workerField, Bool.and_eq_true] at good
  have seen := good.2.1.2
  rw [Gate.package_input] at seen ⊢
  exact witnessed seen i rule

end Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
