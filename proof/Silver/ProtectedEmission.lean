module

public import Silver.ProtectedAssessmentSource
public import Silver.ProtectedReportSites

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Packages.ProtectedObjects.Locking
namespace Ali

/-- A path in the exported groups. A locking representative is independent
of direct-call elimination. Neither the source acquisition bits nor any
success or reporting flag occurs in this definition. -/
inductive Path (e : Exports) : Caller → Prop
  | lock {who group id} : group ∈ e.groups → group.owner = .caller who →
      group.locking = some id → Path e who
  | call {who group id} : group ∈ e.groups → group.owner = .caller who →
      Symbol.caller (.routine id) ∈ group.targets → Path e (.routine id) → Path e who

theorem reaches_iff_path {info : PackageBindings.Metadata} {e : Exports} {who}
    (edge : ∀ c id, e.receipt.calls c id = true → Direct info c id)
    {text : PackageBindings.Text} (complete : PackageBindings.completeMetadata text info = true) :
    Receipt.Reaches info e.receipt who ↔ Path e who := by
  constructor
  · intro p
    induction p with
    | locked mark =>
      obtain ⟨g, row, caller, someId⟩ := (e.lock_iff _).mp mark
      obtain ⟨id, selected⟩ := Option.isSome_iff_exists.mp someId
      exact .lock row caller selected
    | via _ _ call _ ih =>
      obtain ⟨g, row, caller, target⟩ := (e.call_iff _ _).mp call
      exact .call row caller target ih
  · intro p
    induction p with
    | lock row caller named =>
      exact .locked ((e.lock_iff _).mpr ⟨_, row, caller, Option.isSome_iff_exists.mpr ⟨_, named⟩⟩)
    | @call c g id row caller target _ ih =>
      have called := (e.call_iff c id).mpr ⟨g, row, caller, target⟩
      obtain ⟨pos, bound, _, earlier⟩ := direct_invariant complete (edge c id called)
      refine .via pos ?_ called ih
      cases c with
      | main =>
        rw [PackageBindings.completeMetadata_count complete] at bound
        exact bound
      | routine => exact earlier _ rfl

end Ali

namespace Assess
variable {ctx : Context} {sources : ApplicationUnits.Bundle} {host : Driver.Host}
  {reading : Reading ctx sources}

/-- Authentic indexed ALIs and the optional work order of this job.
GNAT may eliminate a call. Its two channels must agree on whether a
ceiling check is issued, and retained sites must be original sites.
All Silver reader results and masks are proved below. -/
structure Translation (host : Driver.Host) (reading : Reading ctx sources)
    (dir : Directory) (exports : Ali.Exports) (ceiling : Bool) : Prop where
  paths : Paths (Driver.job host reading) dir
  layout : Ali.Format (Driver.job host reading) (units (Driver.job host reading) dir) exports
  checksum : exports.main.hash = exports.packageUnit.hash
  original : Receipt.Retained reading exports.receipt exports.lockTarget
  order : Why.Emitted (owner (Driver.job host reading)) (model (Driver.job host reading) dir) ceiling
  agreement : Ali.Path exports .main ↔ ceiling = true

theorem Translation.decoded {dir exports ceiling}
    (emitted : Translation host reading dir exports ceiling)
    (selected : mode (Driver.job host reading).analysis = true) :
    let unit := Driver.job host reading
    let r := finished exports.receipt ceiling
    read unit dir = some r ∧ Receipt.Producer unit.analysis r ∧
      Receipt.Written reading.metadata r reading.acquisitionEdge := by
  have fmt := emitted.layout
  have sites := emitted.original
  have bound := sites.sourceBound fmt.representative
  have actual := extract_exact fmt emitted.checksum bound (Ali.capacities host reading)
    sites.lockSource emitted.order
  have paths := Ali.reaches_iff_path sites.direct reading.metadata_complete (who := .main)
  have updated : Receipt.Retained reading (finished exports.receipt ceiling) exports.lockTarget :=
    ⟨sites.calls, sites.locks, sites.operations, sites.locals,
      fun who id called reach => sites.acquiring who id called (reaches.mp reach)⟩
  refine ⟨?_, updated.producer fmt.representative rfl rfl (reaches.trans (paths.trans emitted.agreement)),
    updated.written fmt.representative⟩
  rw [read, ite_eq_left (ready_of_mode host reading selected)]
  exact actual

end Assess
end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
