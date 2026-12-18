module

public import Silver.StaticTaskToolDriver
public import Silver.StaticTaskPolicySource
public import Silver.StaticTaskGraphSource
public import Silver.StaticTaskTraversal
public import Silver.StaticTaskPhysical
public import Silver.StaticTaskLexical
public import Silver.PeriodicAccepted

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

/-- The environment indexes a file observation by the original job, generated
work and proof steps. Faithful issuance specifies the producer's physical
records. It does not assume that Silver accepted the inventory or the reports. -/
structure Producer (host : Host) (a : Inventory ctx sources)
    (tools : Tools a.original.workers.length Artifact)
    (issued : Job → Generated a.original.workers.length → Nat → Observation → Prop) : Prop where
  produces : ∀ output v, tools.prove (a.reading.job host) output v →
    ∃ o, issued (a.reading.job host) output v o
  faithful : ∀ output v o, issued (a.reading.job host) output v o →
    Nonempty (Evidence o (a.reading.job host) a.original.workers)

/-- Ordinary task delivery requires the original reader's untimed mode.
Lower-level execution results are conditional on a supplied tool contract.
For a clock context the corresponding source theorem uses Periodic.Contract
and Periodic.Execution, including delays and exhausted-loop stutters.
The trace here ends at the request to publish. -/
structure Delivery (host : Host) (a : Inventory ctx sources)
    (tools : Tools a.original.workers.length Artifact)
    (issued : Job → Generated a.original.workers.length → Nat → Observation → Prop)
    (workspace : Workspace) (artifact : Artifact) (steps : Nat) : Prop where
  untimed : a.periodMS = 0
  prepared : PreparedTask host a (a.reading.job host)
  execution : Execution host tools a.reading artifact steps
  invocation :
    let unit := a.reading.job host
    ∃ output p g v l b o,
      Run tools host a.reading output artifact steps ∧ Coverage tools host a.reading output ∧
      tools.parse unit p ∧ tools.generate unit output g ∧ tools.prove unit output v ∧
      tools.verifyFixedLibrary unit l ∧ tools.build unit artifact b ∧ steps = p + g + v + l + b ∧
      issued unit output v o ∧ ReportsMatch o.responses unit a.original.workers ∧
      o.libraries = unit.libraries ∧
      (∀ i : Fin a.original.workers.length,
        SelectedTarget a.original.workers i ∧
        (∀ k, Duty.worker i (a.reading.site i) k ∈ output.extra ∧
          Duty.Valid a.reading (.worker i (a.reading.site i) k)) ∧
        ∀ rule, ((o.report (packageReportPath unit) (Gate.packageInput unit a.original.workers)).rows.filter
          (pair i.val rule)).length = 1) ∧
      .publish ∈ run (acceptsTask tools output artifact workspace a.original.workers
        o.responses o.libraries) (routeWith unit a.original.workers)

theorem delivered {tools : Tools a.original.workers.length Artifact} {issued}
    (declined : (ctx.answer sources bounded).accepted = false)
    (admitted : inspect ctx sources bounded = some a)
    (untimed : a.periodMS = 0)
    (contract : Contract host tools a.reading)
    (stable : Stable (a.reading.job host) workspace)
    (producer : Producer host a tools issued) :
    (∀ cmd, dispatch ctx sources bounded host cmd =
      if cmd = .check then .checked else .compile (a.reading.job host) a.original.workers (cmd == .run)) ∧
    Gate.Original (ctx.answer sources bounded) (inspection ctx sources bounded)
      (a.reading.job host) a.original.workers ∧
    ∃ artifact steps, Delivery host a tools issued workspace artifact steps := by
  obtain ⟨artifact, steps, execution⟩ := a.automatic contract
  obtain ⟨output, ran, covered, _, duties, valid⟩ := execution.generated
  obtain ⟨p, g, v, l, b, parsed, generated, proved, libraries, built, total⟩ := ran.phases
  obtain ⟨o, observed⟩ := producer.produces output v proved
  obtain ⟨e⟩ := producer.faithful output v o observed
  have matched := report_match admitted e
  have publication := task_requests_iff ran stable a.original.workers o.responses o.libraries
  refine ⟨fun cmd => (task_dispatch declined admitted host cmd).1,
    (task_dispatch declined admitted host .compile).2, artifact, steps, untimed, prepared_task host a,
    execution, output, p, g, v, l, b, o, ran, covered, parsed, generated, proved, libraries, built,
    total, observed, matched, e.runtime, ?_, publication.mpr ⟨matched, e.runtime⟩⟩
  intro i
  refine ⟨inventory_target host admitted i, ?_, fun rule => assessed_worker matched i rule⟩
  intro k
  have present := (duties _).mpr (Required.worker i k)
  exact ⟨present, valid _ present⟩

open ScalarFunctions ScalarFunctions.Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarFunctions.Initializers MainPhysical
open ApplicationPackageSourceBridge (WrapperStorage)
open WorkerScanner.PackageCompletion (ObjectStorage)

/-- Apply the delivery argument to the physical fallback, preserving the
two source-reader results and the finite route's precedence. -/
theorem physical_delivered {lib : SourceLibraries} {ambient : ApplicationNative.Locals}
    {storage : WrapperStorage} {backing : ObjectStorage}
    {a : Inventory (lib.context ambient storage) sources}
    {tools : Tools a.original.workers.length Artifact} {issued}
    (declined : (InspectNative.Physical.finite lib ambient storage backing sources bounded).accepted = false)
    (admitted : InspectNative.Physical.run lib ambient storage backing sources bounded = some a)
    (untimed : a.periodMS = 0)
    (contract : Contract host tools a.reading)
    (stable : Stable (a.reading.job host) workspace)
    (producer : Producer host a tools issued) :
    InspectNative.Physical.Direct lib ambient storage backing a ∧ InspectNative.Exclusion a ∧
    (∀ cmd, dispatch (lib.context ambient storage) sources bounded host cmd =
      if cmd = .check then .checked else .compile (a.reading.job host) a.original.workers (cmd == .run)) ∧
    ∃ artifact steps, Delivery host a tools issued workspace artifact steps := by
  obtain ⟨first, second⟩ := InspectNative.Physical.selected_reading declined admitted
  obtain ⟨selected, _, result⟩ := delivered first second untimed contract stable producer
  exact ⟨InspectNative.Physical.direct a backing, InspectNative.exclusion a, selected, result⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Tool.Driver
