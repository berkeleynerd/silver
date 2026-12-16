module

public import Silver.StaticTaskInventory
public import Silver.StaticTaskToolPipeline

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Inventory
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Protected.Driver (Host)

variable {ctx : Context} {sources : ApplicationUnits.Bundle}
  (a : Inventory ctx sources)

/-- The worker ordinal, declaration and call operands for discharge all
come from the same completion of the actual source. Only the proof of the
operation table is chosen. There is no choice of task name or target. -/
def reading : Tool.Reading a.original a.original.workers.length where
  mainName := a.original.mainName
  declaration i := (a.worker i).declaration
  objectName i := (a.worker i).objectName
  operationName i := (a.worker i).operationName
  target i := (a.worker i).target
  barrier := a.barrier
  safe := Classical.choice a.safety
  bounded := by have := a.count; omega
  targeted := targeted_all a.called
  names := a.named

theorem metadata : a.reading.analysis.packageInfo = a.original.finalInfo := rfl

/-- The private guard and the unique possible caller are recovered
from the very same original-unit inventory. Reaches includes Main and
arbitrarily many intermediate routine calls. -/
theorem entry_source {b : Barrier} (present : a.barrier = some b) :
    ApplicationPackageNames.EntryBinding (sources.pool.take sources.used) a.original.finalInfo b.cell ∧
      ∃ i, Tool.Reaches a.reading (.worker i) b.target ∧
        ∀ caller, Tool.Reaches a.reading caller b.target → caller = .worker i :=
  ⟨(a.barrier_source present).2, Tool.entry_caller (reading := a.reading) present⟩

theorem obligations :
    Protected.Finished (Tool.inventory a.reading a.reading.checks (Tool.duties a.reading)) ∧
    (∀ check ∈ a.reading.checks, check.Valid) ∧
    ∀ d, Tool.Required a.reading d → d ∈ Tool.duties a.reading ∧ d.Valid a.reading :=
  Tool.complete a.reading

theorem automatic {Artifact : Type} {host : Host}
    {tools : Tool.Tools a.original.workers.length Artifact}
    (contract : Tool.Contract host tools a.reading) :
    ∃ artifact steps, Tool.Execution host tools a.reading artifact steps :=
  Tool.automatic_pipeline contract

/-- The successful branch of the decidable analysis supplies the entire
workload, including each distinct worker on a shared operation. -/
theorem admitted {bounded : sources.Representable}
    (result : inspect ctx sources bounded = some a) :
    (inspect ctx sources bounded).map (fun inv => inv.reading.analysis) =
      some {accepted := true, packageInfo := a.original.finalInfo} ∧
    Protected.Finished (Tool.inventory a.reading a.reading.checks (Tool.duties a.reading)) ∧
    (∀ check ∈ a.reading.checks, check.Valid) ∧
    ∀ d, Tool.Required a.reading d → d ∈ Tool.duties a.reading ∧ d.Valid a.reading := by
  rw [result]
  exact ⟨rfl, a.obligations⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Inventory
