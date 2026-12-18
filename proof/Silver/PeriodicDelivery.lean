module

public import Silver.StaticTaskDelivery
public import Silver.PeriodicAccepted
public import Silver.PeriodicSourceBounds

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools (Context)
open CurrentTools.Protected.Driver
open Policy

variable {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Host}
  {a : Inventory ctx sources} {Artifact : Type} {workspace : Workspace}
  {bounded : sources.Representable}

/-- Timed delivery combines the generated checks, actual package report
and execution relation. The worker proof pair and the five range rows
refer to the same worker. No untimed execution premise is used. -/
structure ClockDelivery (host : Host) (a : Inventory ctx sources)
    (tools : Tools a.original.workers.length Artifact)
    (issued : Job → Generated a.original.workers.length → Nat → Observation → Prop)
    (machine : Periodic.Machine a.original.workers.length Artifact)
    (active : a.periodMS ≠ 0)
    (workspace : Workspace) (artifact : Artifact) (steps : Nat) : Prop where
  prepared : PreparedTask host a (a.reading.job host)
  execution : Periodic.Execution host tools machine (a.timed active) artifact steps
  invocation :
    let unit := a.reading.job host
    ∃ output p g v l b o,
      Run tools host a.reading output artifact steps ∧ Coverage tools host a.reading output ∧
      tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v ∧
      tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧ steps = p + g + v + l + b ∧
      issued unit output v o ∧ ReportsMatch o.responses unit a.original.workers ∧
      o.libraries = unit.libraries ∧
      Periodic.Verified (a.timed active) output (machine.ranges unit output) ∧
      (∃ w after, a.TimedSource active w after ∧ Inventory.UnitSites sources w ∧
        let report := o.report (packageReportPath unit) (Gate.packageInput unit a.original.workers)
        ∃ owner : Timed.Ordinal,
        let binding : Timed.Binding := ⟨owner, w.timing⟩
        Timed.Producer a.original.workers binding ∧
        owner.number = a.timingSlot.val + 1 ∧
        report.Split ∧ report.scanned a.original.workers binding ∧
        report.peerScanned a.original.workers binding ∧
        Timed.Witnesses.runFor true a.original.workers report.proofRows = true ∧
        Timed.Census report.timed binding ∧
        Accepted true a.original.workers unit.analysis.packageInfo.protectedRoutineCount
          (warned report.flow) report.entries ∧
        (report.timed.ranges.map Timed.RangeRow.position).Perm
          ((machine.ranges unit output).map (fun site => site.position w.timing))) ∧
      (∀ i : Fin a.original.workers.length,
        SelectedTarget a.original.workers i ∧
        (∀ k, Duty.worker i (a.reading.site i) k ∈ output.extra ∧
          (a.timed active).Valid (.worker i (a.reading.site i) k)) ∧
        ∀ rule, ((o.report (packageReportPath unit) (Gate.packageInput unit a.original.workers)).rows.filter
          (pair i.val rule)).length = 1) ∧
      .publish ∈ run (acceptsTask tools output artifact workspace a.original.workers
        o.responses o.libraries) (routeWith unit a.original.workers)

theorem clock_delivered {tools : Tools a.original.workers.length Artifact} {issued}
    (declined : (ctx.answer sources bounded).accepted = false)
    (admitted : inspect ctx sources bounded = some a)
    {machine : Periodic.Machine a.original.workers.length Artifact}
    (active : a.periodMS ≠ 0)
    (contract : Periodic.Contract host tools machine (a.timed active))
    (stable : Stable (a.reading.job host) workspace)
    (producer : Producer host a tools issued) :
    (∀ cmd, dispatch ctx sources bounded host cmd =
      if cmd = .check then .checked else .compile (a.reading.job host) a.original.workers (cmd == .run)) ∧
    Gate.Original (ctx.answer sources bounded) (inspection ctx sources bounded)
      (a.reading.job host) a.original.workers ∧
    ∃ artifact steps, ClockDelivery host a tools issued machine active workspace artifact steps := by
  obtain ⟨artifact, steps, execution⟩ := a.timed_automatic active contract
  obtain ⟨output, ran, covered, verified⟩ := execution.generated
  obtain ⟨w, after, source⟩ := a.timed_source active
  obtain ⟨p, g, v, l, b, parsed, generated, proved, libraries, built, total⟩ := ran.phases
  obtain ⟨o, observed⟩ := producer.produces output v proved
  obtain ⟨e⟩ := producer.faithful output v o observed
  have matched := report_match admitted e
  obtain ⟨owner, role, index⟩ := timed_binding source.toPeriodicSource
  have domain : Counts (a.reading.job host).analysis.packageInfo.protectedRoutineCount
      a.original.workers.length := by
    change Counts a.original.finalInfo.protectedRoutineCount a.original.workers.length
    rw [← a.bound.routines]
    have count := a.count
    exact ⟨a.bound.positive, a.bound.bounded, by omega⟩
  obtain ⟨census, claims⟩ := assessed_periodic matched role domain
  have split := e.packageReport.split rfl ⟨owner, w.timing⟩
    (by rw [Gate.package_input]; exact role.selected)
  have scanned := assessed_mixed matched role domain split
  have peer := assessed_peer active index role census claims split
  have witnesses := assessed_witnesses matched role domain
  have aligned := (Timed.original_sites census).trans
    (verified.ranges.map (fun (site : Periodic.RangeSite) => site.position w.timing)).symm
  have publication := task_requests_iff ran stable a.original.workers o.responses o.libraries
  refine ⟨fun cmd => (task_dispatch declined admitted host cmd).1,
    (task_dispatch declined admitted host .compile).2, artifact, steps, prepared_task host a,
    execution, output, p, g, v, l, b, o, ran, covered, parsed, generated, proved, libraries, built,
    total, observed, matched, e.runtime, verified,
    ⟨w, after, source, source.toPeriodicSource.unit_sites, owner, role, index, split, scanned, peer,
      witnesses, census, claims, aligned⟩, ?_, publication.mpr ⟨matched, e.runtime⟩⟩
  intro i
  refine ⟨inventory_target host admitted i, ?_, fun rule => assessed_worker matched i rule⟩
  intro k
  have present := (verified.required _).mpr (Required.worker i k)
  exact ⟨present, verified.valid _ present⟩

open ScalarFunctions ScalarFunctions.Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarFunctions.Initializers MainPhysical
open ApplicationPackageSourceBridge (WrapperStorage)
open WorkerScanner.PackageCompletion (ObjectStorage)

/-- Apply the delivery argument to the physical fallback, preserving the
two source-reader results and the finite route's precedence. -/
theorem physical_clock_delivered {lib : SourceLibraries} {ambient : ApplicationNative.Locals}
    {storage : WrapperStorage} {backing : ObjectStorage}
    {a : Inventory (lib.context ambient storage) sources}
    {tools : Tools a.original.workers.length Artifact} {issued}
    (declined : (InspectNative.Physical.finite lib ambient storage backing sources bounded).accepted = false)
    (admitted : InspectNative.Physical.run lib ambient storage backing sources bounded = some a)
    {machine : Periodic.Machine a.original.workers.length Artifact}
    (active : a.periodMS ≠ 0)
    (contract : Periodic.Contract host tools machine (a.timed active))
    (stable : Stable (a.reading.job host) workspace)
    (producer : Producer host a tools issued) :
    InspectNative.Physical.Direct lib ambient storage backing a ∧ InspectNative.Exclusion a ∧
    (∀ cmd, dispatch (lib.context ambient storage) sources bounded host cmd =
      if cmd = .check then .checked else .compile (a.reading.job host) a.original.workers (cmd == .run)) ∧
    ∃ artifact steps, ClockDelivery host a tools issued machine active workspace artifact steps := by
  obtain ⟨first, second⟩ := InspectNative.Physical.selected_reading declined admitted
  obtain ⟨selected, _, result⟩ := clock_delivered first second active contract stable producer
  exact ⟨InspectNative.Physical.direct a backing, InspectNative.exclusion a, selected, result⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
