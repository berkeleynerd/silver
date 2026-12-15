module

public import Silver.ProtectedToolSafety
public import Silver.ProtectedToolReceiptCore

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Packages.ProtectedObjects.Locking PackageBindings ApplicationAdmission

namespace Receipt
variable {ctx : Context} {sources : ApplicationUnits.Bundle}

/-- Even a producer-selected aggregated Main check is backed by a particular
potential acquisition whose proof does not depend on any producer pruning. -/
theorem covered (reading : Reading ctx sources) {r : Receipt}
    (producer : Producer (ctx.answer sources reading.represented) r)
    (required : r.modelCeiling = true) :
    ∃ caller id, Direct reading.metadata caller id ∧ holds reading.metadata (.routine id) = true ∧
      Duty.acquire reading.metadata.protectedObject caller id ∈ duties reading.metadata ∧
      Duty.Valid reading (.acquire reading.metadata.protectedObject caller id) := by
  have reached := producer.why.mpr required
  have retained {caller} (path : Reaches reading.metadata r caller) : ∃ c, r.locks c = true := by
    induction path with
    | locked mark => exact ⟨_, mark⟩
    | via _ _ _ _ ih => exact ih
  obtain ⟨caller, mark⟩ := retained reached
  obtain ⟨id, edge, locked⟩ := producer.locking caller mark
  exact ⟨caller, id, edge, locked, (complete reading).2.2 _ (.acquire edge locked)⟩

theorem assessment_iff (reading : Reading ctx sources) {r : Receipt}
    (producer : Producer (ctx.answer sources reading.represented) r) :
    assessment (ctx.answer sources reading.represented) r = some r.modelCeiling ↔
      (r.modelCeiling = true → reading.metadata.mainAcquiresProtected = true) := by
  classical
  simp only [assessment, resolved_iff, producer.units, source_bound reading producer, producer.checked,
    producer.why, iff_self, true_and, Reading.metadata]
  split <;> simp_all

theorem assessed (reading : Reading ctx sources) {r : Receipt}
    (producer : Producer (ctx.answer sources reading.represented) r)
    {edge} (written : Written reading.metadata r edge) (scanner : ScanClosure reading.metadata edge) :
    assessment (ctx.answer sources reading.represented) r = some r.modelCeiling :=
  (assessment_iff reading producer).mpr (fun required => propagated written scanner (producer.why.mpr required))

end Receipt
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
