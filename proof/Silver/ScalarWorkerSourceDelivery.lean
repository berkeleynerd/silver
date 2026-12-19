module

public import Silver.ScalarWorkerDelivery
public import Silver.ScalarWorkerPhysicalRun
public import Silver.StaticTaskDelivery

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
open ApplicationUnits
open ApplicationPackageSourceBridge (WrapperStorage)
open ScalarFunctions.Initializers MainPhysical.Application
open MainPhysical.WorkerScanner.PackageCompletion (ObjectStorage)
open CurrentTools.Protected.Driver
open CurrentTools (Context)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

variable {lib : SourceLibraries} {ambient : ApplicationNative.Locals}
  {storage : WrapperStorage} {backing : ObjectStorage} {sources : Bundle}
  {represented : sources.Representable}

/-- The finite analysis runs first. Both original task forms are
preserved in both directions, including the periodic alternative.
The full task return also covers failure in the three-action branch. -/
structure Comparison (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) : Prop where
  words : Silver.Source.lex Silver.Source.outputProfileSpec = some Silver.Source.outputSpecTokens ∧
    Silver.Source.lex Silver.Source.outputProfileBody = some Silver.Source.outputBodyTokens
  inspector : StaticTasks.InspectNative.Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens
  common : StaticTasks.InspectNative.Physical.Comparison lib ambient storage backing sources represented
  scalar : Physical.Comparison lib ambient storage backing sources
  meaning : InspectNative.Meaning (lib.context ambient storage) sources represented
  returns : Physical.run lib ambient storage backing sources represented =
    InspectNative.selection.exec (lib.context ambient storage) sources represented
  previous : ∀ old, Physical.run lib ambient storage backing sources represented = some (.inl old) ↔
    StaticTasks.InspectNative.Physical.run lib ambient storage backing sources represented = some old
  rejected : ∀ host cmd, command (lib.context ambient storage) sources represented host cmd = .rejected ↔
    (StaticTasks.InspectNative.Physical.finite lib ambient storage backing sources represented).accepted = false ∧
      Physical.run lib ambient storage backing sources represented = none

theorem comparison (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) :
    Comparison lib ambient storage backing sources represented := by
  obtain ⟨spec, body, inspector, meaning⟩ :=
    InspectNative.correspondence (lib.context ambient storage) sources represented
  have shared := StaticTasks.InspectNative.Physical.comparison lib ambient storage backing sources represented
  have full := Physical.run_eq lib ambient storage backing sources represented
  refine ⟨⟨spec, body⟩, inspector, shared, Physical.comparison .., meaning,
    full.trans meaning.dispatcher.symm, ?_, ?_⟩
  · intro old
    rw [full, shared.inventory]
    exact meaning.static old
  · intro host cmd
    rw [full, shared.analysis, rejected_iff]

/-- The command selected for a parameterless static or periodic
application is unchanged, with the same original task order. -/
theorem previous {ctx : Context} {old : StaticTasks.Inventory ctx sources}
    (admitted : StaticTasks.inspect ctx sources represented = some old)
    (host : Host) (cmd : Gate.Command) :
    command ctx sources represented host cmd =
      StaticTasks.Tool.Driver.dispatch ctx sources represented host cmd := by
  have retained := ((InspectNative.interpreted ctx sources represented).static old).mpr admitted
  rw [command, inspection, retained, StaticTasks.Tool.Driver.dispatch,
    StaticTasks.Tool.Driver.inspection, admitted]
  rfl

/-- End-to-end result for the scalar arm of the actual selection.
Only the original physical results are supplied. No intermediate
parser success, proved obligation or reader verdict is presumed. -/
theorem physical_delivered {host : Host} {Artifact : Type}
    {a : Inventory (lib.context ambient storage) sources}
    {tools : Tools Artifact} {issued} {workspace : Workspace}
    (declined : (StaticTasks.InspectNative.Physical.finite lib ambient storage backing sources represented).accepted = false)
    (admitted : Physical.run lib ambient storage backing sources represented = some (.inr a))
    (contract : Contract host tools a)
    (stable : Stable (a.job host) workspace)
    (producer : Producer host a tools issued) :
    let ctx := lib.context ambient storage
    Comparison lib ambient storage backing sources represented ∧
    Physical.Direct lib ambient storage backing a ∧
    Budget ctx sources represented ∧ (inspection ctx sources represented).workers = a.original.workers ∧
    Gate.Original (ctx.answer sources represented) (inspection ctx sources represented).shared
      (a.job host) a.topology.shared.workers ∧
    (∀ cmd, command ctx sources represented host cmd =
      if cmd = .check then .checked else .compile (a.job host) a.topology.shared.workers (cmd == .run)) ∧
    ∃ artifact steps, Delivery host a tools issued workspace artifact steps := by
  rw [StaticTasks.InspectNative.Physical.finite_eq] at declined
  rw [Physical.run_eq] at admitted
  exact ⟨comparison .., Physical.direct a backing, delivered declined admitted contract stable producer⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Driver
