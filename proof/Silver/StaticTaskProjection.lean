module

public import Silver.StaticTaskPolicySource
public import Silver.StaticTaskBoundSource
public import Silver.StaticTaskWidths
public import Silver.ProtectedToolNative
public import Silver.StaticTaskGraphSource
public import Silver.PeriodicAliGroups
public import Silver.PeriodicReferences
public import Silver.PeriodicWitness
public import Silver.PeriodicSource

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
  /-- One decoded worker proof array, in its original order. -/
  proofRows : List Timed.Witnesses.Item
  externalDeclarations : List Timed.Declaration
  externalReferences : List Timed.Edge
  /-- Original decoded reference lists for the periodic worker. -/
  mixed : Predicate → List Timed.Mixed.Item

def Projection.rows (p : Projection) : List Row :=
  Timed.Witnesses.declarations p.proofRows

def Projection.timed (p : Projection) : Timed.Records :=
  ⟨Timed.Witnesses.ranges p.proofRows, p.externalDeclarations, p.externalReferences⟩

open Timed.Mixed in
/-- Relate the ordinary and external columns to the same two input lists.
This says nothing about whether either scan succeeds. The claim keys are
retained even if the external column is reordered. -/
structure Projection.Split (p : Projection) (owner : Timed.Ordinal) : Prop where
  origin : ∀ k, entry owner k (p.mixed k) ∈ p.entries
  external : (combined owner (p.mixed .effects) (p.mixed .aorte)).Perm p.timed.references

def Projection.scanned (p : Projection) (ws : Gate.Workers) (b : Timed.Binding) : Prop :=
  Timed.Mixed.run ws b .effects (p.mixed .effects) = true ∧
    Timed.Mixed.run ws b .aorte (p.mixed .aorte) = true

open Timed.Mixed in
/-- The reference part of the projected flag checks can be replaced in
either direction by scans of the original lists. No successful flag,
claim census or permitted order is assumed here. -/
theorem Projection.scanned_iff {p : Projection} {ws : Gate.Workers} {b : Timed.Binding}
    (split : p.Split b.owner) (role : Timed.Producer ws b) :
    p.scanned ws b ↔
      (∀ k, (actions (p.mixed k)).Perm (assumptions ws (worker b.owner k))) ∧
      p.timed.references.Perm (Timed.requiredEdges b.owner) := by
  rw [scanned, both_iff role]
  constructor
  · rintro ⟨eff, rte, refs⟩
    refine ⟨?_, split.external.symm.trans refs⟩
    intro k
    cases k
    · exact eff
    · exact rte
  · exact fun h => ⟨h.1 .effects, h.1 .aorte, split.external.trans h.2⟩

def Projection.column (p : Projection) : (f : Dispatch.Field) → f.value
  | .flow => p.flow
  | .proof => p.rows
  | .assumptions => p.entries

def Projection.claims (p : Projection) (owns : Bool) (input : Gate.ReportInput) : Prop :=
  Accepted owns input.workers input.unit.analysis.packageInfo.protectedRoutineCount (warned p.flow) p.entries

def Projection.flags (p : Projection) (owns : Bool) (input : Gate.ReportInput) : Gate.Flags :=
  ⟨p.readable, p.tooLong, decide (Bounds.report.run input) &&
    (p.column Dispatch.diagnosticField).all (inScope owns input.unit.analysis.packageInfo.protectedRoutineCount) &&
    p.timed.check (Timed.active owns input.workers) &&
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
  timing : Timed.Printed p.timed (Timed.active owns input.workers)
  split : owns = true → ∀ b, Timed.active true input.workers = some b → p.Split b.owner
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
  have timing := (Timed.accepts _ _).mpr faithful.timing
  have flow := List.all_eq_true.mpr faithful.advisories
  have checksPassed := (Bounds.report_iff q).mpr context
  simp only [Gate.Flags.usable, Projection.flags, Projection.column,
    Dispatch.diagnosticField, Dispatch.claimField, Dispatch.workerField, faithful.io, faithful.bounded, decide_eq_true checksPassed,
    flow, timing, selected, verified, Bool.not_false, Bool.and_self]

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

/-- Both consumers recover the entry at the same original byte offset. -/
theorem ali_barrier (host : Host) (a : Inventory ctx sources) :
    Graph.Entries.declared (a.reading.job host) = a.barrier.isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [Graph.Entries.declared, decide_eq_true_eq]
  exact a.barrier_iff.symm

/-- The physical entry and the ordered clock worker are recovered from
the reader. Producer faithfulness need not assume either alignment. -/
theorem clock_roles (host : Host) (a : Inventory ctx sources) (active : a.periodMS ≠ 0) :
    Graph.Periodic.enabled.run a.original.workers = true ∧
    Graph.Periodic.producer.run a.original.workers = (a.owner active).val + 1 ∧
    Graph.Periodic.aligned.run a.original.workers
      (Graph.Entries.declared (a.reading.job host)) = true := by
  refine Graph.Periodic.roles (a.owner active) ?_ active (a.owner_target active) (a.peer_target active)
  rw [ali_barrier]
  rcases (a.periodic active).2 with ⟨one, _, no⟩ | ⟨two, _, b, yes⟩
  · exact .inl ⟨one, by simp [no]⟩
  · exact .inr ⟨two, by simp [yes]⟩

theorem clock_alignment (host : Host) (a : Inventory ctx sources) :
    Graph.Periodic.Aligned (a.reading.job host) a.original.workers := by
  intro enabled
  by_cases active : a.periodMS ≠ 0
  · exact (clock_roles host a active).2.2
  have direct : Reader.selected sources = false := by
    simpa using mt a.periodic_iff.mpr active
  have off := Graph.Periodic.ordinary (ws := a.original.workers)
    (fun w h => by rw [a.ordinary_timing direct w h])
  exact (Bool.false_ne_true (off.symm.trans enabled)).elim

/-- The five sites and the procedure target come from the same row in
the original inventory. The observer cannot choose a different owner. -/
theorem timed_binding {w : Reader.Worker} {after : Nat} (source : a.PeriodicSource w after) :
    ∃ owner, Timed.Producer a.original.workers ⟨owner, w.timing⟩ ∧
      owner.number = a.timingSlot.val + 1 := by
  have positive : w.timing.periodMS ≠ 0 := by rw [source.duration]; exact Nat.ne_of_gt source.positive.1
  have eq : a.timingSlot.val = Reader.timedIndex a.original.workers := rfl
  rw [eq]
  rcases source.rows with ⟨h, _⟩ | ⟨c, b, h | h, _, ordinary, _⟩
  · refine ⟨.first, ?_, ?_⟩ <;> rw [h]
    · constructor <;> simp [Timed.active, Timed.Ordinal.number, positive, source.target]
    · simp [Timed.Ordinal.number, Reader.timedIndex]
  · refine ⟨.first, ?_, ?_⟩ <;> rw [h]
    · constructor <;> simp [Timed.active, Timed.Ordinal.number, positive, source.target]
    · simp [Timed.Ordinal.number, Reader.timedIndex, positive]
  · refine ⟨.second, ?_, ?_⟩ <;> rw [h]
    · constructor <;> simp [Timed.active, Timed.Ordinal.number, positive, source.target, ordinary]
    · simp [Timed.Ordinal.number, Reader.timedIndex, positive, ordinary]

open Graph Graph.Entries in
/-- With arbitrary tokenized bytes at the four actual paths, a successful
assessment must identify the one caller that can reach the entry in the
source call graph. Both phases of each unit agree, Main has an empty
entry-call set, and all other workers have empty entry-call sets. -/
theorem ali_entry_caller {b : Barrier} {rows mainRows : List CurrentTools.Protected.Ali.Line}
    {files : Files}
    (present : a.barrier = some b)
    (accepted : ReportsMatch o.responses (a.reading.job host) a.original.workers)
    (observed : openFiles (Gate.taskCall.inputs (a.reading.job host) a.original.workers) o.lookup =
      some files)
    (mainPhysical : CurrentTools.Protected.Ali.Layout files.main mainRows)
    (physical : CurrentTools.Protected.Ali.Layout files.packageFinal rows) :
    let ns := forJob (a.reading.job host) a.original.workers
    files.main = files.mainPhaseOne ∧ files.packageFinal = files.packagePhaseOne ∧
    Census (Graph.Entries.context (a.reading.job host) a.original.workers true) mainRows ∧
    Census (Graph.Entries.context (a.reading.job host) a.original.workers false) rows ∧
    [graphTag.toList, queueTag, ns.entryName.toList, zero] ∈ rows ∧
    ∃ i, Reaches a.reading (.worker i) b.target ∧
      (∀ caller, Reaches a.reading caller b.target → caller = .worker i) ∧
      ∀ j : Fin a.original.workers.length, ∃ row ∈ rows,
        Shape (.globals (ns.worker (j.val + 1) ++ taskSuffix).toList taskKind
          (if j = i then some ns.entryName.toList else none)) row := by
  have entry : declared (a.reading.job host) = true := by
    simp [ali_barrier, present]
  have passed := accepted.2.1
  dsimp only [Observation.responses] at passed
  obtain ⟨actual, _, _, opened, mainRead, libRead, _⟩ := accepted_reads passed
  rw [observed] at opened
  cases Option.some.inj opened
  obtain ⟨mainPaired, mainAudit⟩ := Graph.Native.readUnit_entries mainPhysical mainRead
  obtain ⟨paired, census⟩ := Graph.Native.readUnit_entries physical libRead
  obtain ⟨queue, workers⟩ := package_records (u := a.reading.job host) (ws := a.original.workers) census entry
  obtain ⟨_, i, reaches, unique⟩ := a.entry_source present
  refine ⟨mainPaired, paired, mainAudit, census, queue, i, reaches, unique, ?_⟩
  intro j
  have index : j.val + 1 = 1 ∨ j.val + 1 = 2 := by
    have := a.count
    omega
  have actual : a.original.workers[j.val + 1 - 1]? = some (a.worker j) := by
    rw [Nat.add_sub_cancel]
    exact List.getElem?_eq_getElem j.isLt
  have ordinal := (a.barrier_source present).1
  have target : (a.worker j).target = 2 ↔ j = i := by
    constructor
    · intro hits
      exact Caller.worker.inj (unique (.worker j) (.direct (hits.trans ordinal.symm)))
    · intro same
      subst j
      have hits : (a.worker i).target = b.target := path_is_direct reaches
      exact hits.trans ordinal
  have selected := workers _ index _ actual
  simp only [target] at selected
  exact selected

/- The original periodic worker supplies the timed selector. A successful
gate identifies every required physical row in the two pairs of ALI files,
including all six direct callees, in arbitrary order within that group. -/
open Graph Graph.Periodic in
theorem ali_periodic_caller {rows mainRows : List CurrentTools.Protected.Ali.Line}
    {files : Files} (active : a.periodMS ≠ 0)
    (accepted : ReportsMatch o.responses (a.reading.job host) a.original.workers)
    (observed : openFiles (Gate.taskCall.inputs (a.reading.job host) a.original.workers) o.lookup =
      some files)
    (mainPhysical : CurrentTools.Protected.Ali.Layout files.main mainRows)
    (physical : CurrentTools.Protected.Ali.Layout files.packageFinal rows) :
    let env := Graph.Periodic.context (a.reading.job host) a.original.workers
    files.main = files.mainPhaseOne ∧ files.packageFinal = files.packagePhaseOne ∧
    Census (env true) mainRows ∧ Census (env false) rows ∧
    ∃ row ∈ rows, Shape (env false) .calls row ∧
      (row.drop 4).Perm (callees.map (Value.bytes (env false))) := by
  have passed := accepted.2.1
  dsimp only [Observation.responses] at passed
  rw [observed] at passed
  have widths := Graph.widths (job_capacity host a) a.bound_worker
    (a.bound.routines ▸ a.bound.bounded)
  obtain ⟨⟨m, mainAudit⟩, paired, census⟩ :=
    Graph.accepted_periodic passed widths mainPhysical physical
  have on := (clock_roles host a active).1
  exact ⟨m, paired, mainAudit, census, direct_calls census on⟩

open Graph Graph.Periodic in
/-- The physical mailbox contains the exact synchronization set for
the original two workers, protected object and clock. Only the same
distinct-name premise already used for the general ALI gate is needed. -/
theorem ali_mailbox {rows mainRows : List CurrentTools.Protected.Ali.Line}
    {files : Files} {b : Barrier} (active : a.periodMS ≠ 0) (present : a.barrier = some b)
    (accepted : ReportsMatch o.responses (a.reading.job host) a.original.workers)
    (observed : openFiles (Gate.taskCall.inputs (a.reading.job host) a.original.workers) o.lookup =
      some files)
    (mainPhysical : CurrentTools.Protected.Ali.Layout files.main mainRows)
    (physical : CurrentTools.Protected.Ali.Layout files.packageFinal rows)
    (distinct : Identified (a.reading.job host) a.original.workers false) :
    let env := Graph.Periodic.context (a.reading.job host) a.original.workers false
    files.packageFinal = files.packagePhaseOne ∧
    (∀ k ∈ mailboxSlots, ∃ row ∈ rows, Shape env k row) ∧
    ∃ row ∈ rows, Shape env .mailboxSync row ∧
      (row.drop 3).Perm (mailboxObjects.map (Value.bytes env)) := by
  obtain ⟨_, paired, _, census, _⟩ :=
    ali_periodic_caller active accepted observed mainPhysical physical
  have on := (clock_roles host a active).1
  have entry : Graph.Entries.declared (a.reading.job host) = true := by
    simp [ali_barrier, present]
  have capacity := job_capacity host a
  have widths := Graph.widths capacity a.bound_worker (a.bound.routines ▸ a.bound.bounded)
  exact ⟨paired, mailbox_rows census on entry, mailbox_synchronization census on entry
    capacity widths distinct a.bound_worker (WorkerSpans.not_object a)⟩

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
    e.mainLayout e.packageLayout capacity widths e.distinct (clock_alignment host a)]
  exact Graph.matched e.mainLayout e.packageLayout capacity
    widths e.distinct (clock_alignment host a) e.checksum e.release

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

/-- Necessary conditions of the actual package gate, independent of
faithful producer issuance. The ordinary and timed columns come from
one observation at one package path. -/
theorem assessed_periodic (ok : ReportsMatch o.responses unit ws) {b : Timed.Binding}
    (role : Timed.Producer ws b)
    (domain : Counts unit.analysis.packageInfo.protectedRoutineCount ws.length) :
    let p := o.report (packageReportPath unit) (Gate.packageInput unit ws)
    Timed.Census p.timed b ∧
      Accepted true ws unit.analysis.packageInfo.protectedRoutineCount (warned p.flow) p.entries := by
  have good := ok.1
  simp only [Observation.responses, Gate.Flags.usable, Projection.flags, Projection.column,
    Dispatch.diagnosticField, Dispatch.claimField, Dispatch.workerField, Bool.and_eq_true] at good
  have timing := good.2.1.1.2
  have refs := good.2.2
  rw [Gate.package_input] at timing refs ⊢
  change Timed.Records.check _ (Timed.active true ws) = true at timing
  rw [role.selected] at timing
  exact ⟨(Timed.check_iff _ _).mp timing, (Dispatch.visit_iff domain).mp refs⟩

/-- Recover the seven or nine exact scans from a single decoded array,
without assuming successful or grouped rows. -/
theorem assessed_witnesses (ok : ReportsMatch o.responses unit ws) {b : Timed.Binding}
    (role : Timed.Producer ws b)
    (domain : Counts unit.analysis.packageInfo.protectedRoutineCount ws.length) :
    let p := o.report (packageReportPath unit) (Gate.packageInput unit ws)
    Timed.Witnesses.runFor true ws p.proofRows = true := by
  obtain ⟨census, _⟩ := assessed_periodic ok role domain
  have good := ok.1
  simp only [Observation.responses, Gate.Flags.usable, Projection.flags, Projection.column,
    Dispatch.diagnosticField, Dispatch.claimField, Dispatch.workerField, Bool.and_eq_true] at good
  have seen := good.2.1.2
  rw [Gate.package_input] at seen census ⊢
  exact (Timed.Witnesses.run_iff role _).mpr ⟨seen, census.valid, census.witnesses⟩

/-- Use the actual flags, independent of successful producer issuance,
to check both original arrays at the observed package path. -/
theorem assessed_mixed (ok : ReportsMatch o.responses unit ws) {b : Timed.Binding}
    (role : Timed.Producer ws b)
    (domain : Counts unit.analysis.packageInfo.protectedRoutineCount ws.length) :
    let p := o.report (packageReportPath unit) (Gate.packageInput unit ws)
    p.Split b.owner → p.scanned ws b := by
  intro p split
  obtain ⟨census, claims⟩ := assessed_periodic ok role domain
  apply (Projection.scanned_iff split role).mpr
  refine ⟨?_, census.references⟩
  intro k
  exact claims.edges _ (split.origin k)

end Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
