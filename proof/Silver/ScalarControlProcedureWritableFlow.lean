module

public import Silver.ScalarProcedureCallNativeFlow
public import Silver.PredicateBodyFlowValidity

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ApplicationPackages

private theorem writableFlow {c : Invocation} {i row} (writable : WritableAt c.site (c.parameter i) row)
    (typed : (c.parameter i).bounds.Bounded) {scan : ApplicationScan} (ready : scan.scan.FlowReady c.site.ctx) :
    (c.site.updateWritable c.id c.after i row scan).scan.FlowReady c.site.ctx := by
  unfold Site.updateWritable
  dsimp only [BodyScan.FlowReady]
  split
  · rename_i present
    have accepted := writable.accepted
    rw [writable.target] at present accepted ⊢
    exact procedureTargetActual_flowReady c.site.text.bytes c.site.ctx row.first c.site.before.scan.facts
      scan.scan (c.parameter i) ready typed accepted present
  · exact ready

private theorem rowFlow {file bodies i arg target} {c : Invocation} {rows : Nat → Actual}
    (row : ArgumentAt file bodies c.site (c.parameter i) (rows i) arg target)
    (typed : (c.parameter i).bounds.Bounded) {read slots} {scan next : ApplicationScan}
    (ready : scan.scan.FlowReady c.site.ctx)
    (checked : c.site.checkRow read c.id c.after slots rows scan i = some next) : next.scan.FlowReady c.site.ctx := by
  unfold Site.checkRow at checked
  dsimp only at checked
  split at checked
  · contradiction
  · split at checked
    · rename_i hasObject
      split at checked
      · contradiction
      · split at checked
        · contradiction
        · cases checked
          cases row with
          | expression _ absent _ _ _ => rw [absent] at hasObject; contradiction
          | output _ writable _ | inputOutput _ writable _ => exact writableFlow writable typed ready
    · cases checked
      exact ready

/-- Checking explicit output formals updates the actual writable target with
the admitted formal bounds. Every other row preserves its incoming flow. -/
theorem ArgumentsAt.checkedFlow {file bodies c rows order inputs outputs}
    (actuals : ArgumentsAt file bodies c rows order inputs outputs)
    (typed : ∀ i ∈ order, (c.parameter i).bounds.Bounded) {read slots} {scan result : ApplicationScan}
    (ready : scan.scan.FlowReady c.site.ctx)
    (checked : c.site.checkRows read c.id c.after slots rows scan order = some result) :
    result.scan.FlowReady c.site.ctx := by
  induction actuals generalizing scan with
  | nil => cases checked; exact ready
  | @cons i rest _ _ _ _ first _ ih =>
    obtain ⟨next, row, tail⟩ := Option.bind_eq_some_iff.mp checked
    exact ih (fun j mem => typed j (List.mem_cons_of_mem _ mem))
      (rowFlow first (typed i List.mem_cons_self) ready row) tail

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
