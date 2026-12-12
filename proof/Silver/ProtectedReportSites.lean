module

public import Silver.ProtectedReportSitesReading
public import Silver.ProtectedToolReceiptCore

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Receipt
open Packages.ProtectedObjects Packages.ProtectedObjects.Locking PackageBindings ApplicationAdmission

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

/-- A retained ALI row has an original invocation at its own caller.
Eliminated sites need not give rise to a row. A locking call can survive
even when the corresponding direct-call entry has disappeared. Its original
site and syntactic acquisition witness therefore stand on their own. -/
structure Retained (reading : Reading ctx sources) (r : Receipt)
    (lockTarget : Caller → Nat → Bool) : Prop where
  calls : ∀ caller id, r.calls caller id = true → reading.site (.routine id) caller
  locks : ∀ caller id, lockTarget caller id = true →
    reading.site (.routine id) caller ∧ reading.acquisitionEdge caller id
  operations : ∀ caller op, r.runtimeCalls caller op = true → reading.site (.runtime op) caller
  locals : ∀ id op, r.localRuntimeCalls id op = true →
    reading.declarationSite (.localProcedure id op)
  acquiring : ∀ caller id, r.calls caller id = true →
    Reaches reading.metadata r (.routine id) →
    reading.acquisitionEdge caller id

namespace Retained
variable {reading : Reading ctx sources} {r : Receipt} {lockTarget : Caller → Nat → Bool}

theorem direct (sites : Retained reading r lockTarget) (caller id) (call : r.calls caller id = true) :
    Direct reading.metadata caller id :=
  reading.direct_of_site (sites.calls caller id call)

theorem lockSource (sites : Retained reading r lockTarget) (caller id) (kept : lockTarget caller id = true) :
    Direct reading.metadata caller id :=
  reading.direct_of_site (sites.locks caller id kept).1

theorem runtime (sites : Retained reading r lockTarget) :
    RuntimeBound (ctx.answer sources reading.represented) r := by
  refine ⟨?_, fun id op call => reading.local_recorded (sites.locals id op call)⟩
  intro caller op call
  have source := sites.operations caller op call
  cases caller with
  | main => exact reading.main_recorded source
  | routine => exact reading.routine_recorded source

variable (sites : Retained reading r lockTarget)
    (representative : ∀ caller, r.locks caller = true →
      ∃ id, lockTarget caller id = true ∧ holds reading.metadata (.routine id) = true)
include sites representative

theorem locking (caller) (locked : r.locks caller = true) :
    ∃ id, Direct reading.metadata caller id ∧ holds reading.metadata (.routine id) = true := by
  obtain ⟨id, call, held⟩ := representative caller locked
  exact ⟨id, sites.lockSource caller id call, held⟩

theorem written : Written reading.metadata r reading.acquisitionEdge := by
  refine ⟨?_, sites.acquiring⟩
  intro caller locked
  obtain ⟨id, call, held⟩ := representative caller locked
  exact ⟨id, (sites.locks caller id call).2, held⟩

/-- Owner, target and runtime checking can be established before the
native reader's unit-completeness and model-checking decisions. -/
theorem sourceBound : SourceBound (ctx.answer sources reading.represented) r := by
  have ordinary {caller id} (edge : Direct reading.metadata caller id) :
      ∀ owner, caller = .routine owner → reading.metadata.protectedRoutineCount < owner := by
    rintro owner rfl
    have free := (direct_invariant reading.metadata_complete edge).2.2.1
    exact Nat.lt_of_not_ge (fun inside =>
      Bool.noConfusion (free.symm.trans (decide_eq_true (And.intro edge.1 inside))))
  refine ⟨?_, sites.runtime, ?_⟩
  · intro caller id retained
    have edge := sites.direct caller id retained
    obtain ⟨_, bound, _, earlier⟩ := direct_invariant reading.metadata_complete edge
    rw [completeMetadata_count reading.metadata_complete] at bound
    exact ⟨bound, edge, fun owner same => ⟨ordinary edge owner same, earlier owner same⟩⟩
  · intro caller retained
    obtain ⟨id, edge, locked⟩ := sites.locking representative caller retained
    exact ⟨id, edge, locked, ordinary edge⟩

theorem producer (units : r.completeUnits = true) (checked : r.modelChecked = true)
    (why : Reaches reading.metadata r .main ↔ r.modelCeiling = true) :
    Producer (ctx.answer sources reading.represented) r :=
  ⟨units, sites.direct, sites.locking representative, sites.runtime, checked, why⟩

end Retained
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Receipt
