module

public import Silver.ScalarWorkerApplicationStatementSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
open Compose Predicate ConditionNative.Reached ApplicationPackages ApplicationPackageBodies ApplicationNative
open Initializers.MainPhysical Initializers.MainPhysical.WorkerScanner

private theorem returned_masks (frame : ApplicationTail.Frame) (read : ApplicationTail.Reader)
    (stop : BodyStop) (required : Bool) {state : TailState} {out : ApplicationScan}
    (returned : frame.transition read stop required state = .returned out) (zero : out.scan.position = 0) :
    out.reads = PackageBindings.emptyStateSet ∧ out.writes = PackageBindings.emptyStateSet := by
  unfold ApplicationTail.Frame.transition Tail.reader tailStep at returned
  split at returned
  · dsimp only at returned
    split at returned
    · cases returned
      exact ⟨rfl, rfl⟩
    · contradiction
  · split at returned
    · cases returned
      exact ⟨rfl, rfl⟩
    · rename_i healthy
      cases returned
      exact False.elim (healthy (Or.inl zero))

private theorem tail_masks (frame : ApplicationTail.Frame) (read : ApplicationTail.Reader)
    (stop : BodyStop) (required : Bool) {state : TailState} {fuel : Nat} {out : ApplicationScan}
    (found : tailFuel (frame.transition read stop required) fuel state = some out) (zero : out.scan.position = 0) :
    out.reads = PackageBindings.emptyStateSet ∧ out.writes = PackageBindings.emptyStateSet := by
  have path := tailFuel_sound found
  clear found
  revert zero
  induction path with
  | returned selected => exact returned_masks frame read stop required selected
  | continued _ _ ih => exact ih

/-- Statement callback supplied by the actual ranked tail invocation. Its
weight guard is discharged separately at every reached input cursor. -/
noncomputable def tailStatement {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file)
    (scope : Ordinary.Scope) (before : ApplicationScan) (stop : BodyStop) (required : Bool) : ApplicationTail.Reader :=
  reader (stepOf (below file ⟨.tail stop required, scope, before⟩ (ApplicationScanReader.read w p)))

/-- Executing the source-checked Application_Tail command tree returns the
whole physical result. Failed statements, zero input, a missing required body
and termination at every stop use the same callback and retain both masks. -/
theorem tail_execution {file} (lib : PhysicalLibrary) (p : Ordinary.OriginalBody file)
    (lengths : Ordinary.PhysicalLengths p) (scope : Ordinary.Scope) (before : ApplicationScan)
    (stop : BodyStop) (required : Bool) (entry : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (procedures : Statements.Procedures) (locals : Locals) :
    let frame := tailFrame scope
    ApplicationTail.body.eval (ApplicationTail.functions scope.catalog (tailStatement lib.toPhysicalWorkers p scope before stop required) validBody)
        procedures (frame.fuel before) (frame.enter locals before stop required) =
      some (ApplicationScanReader.read lib.toPhysicalWorkers p ⟨.tail stop required, scope, before⟩) := by
  let site := (⟨.tail stop required, scope, before⟩ : Invocation)
  let step := stepOf (below file site (ApplicationScanReader.read lib.toPhysicalWorkers p))
  let frame := tailFrame scope
  let legal := fun cur : ApplicationScan => PhysicalEntry lib.toPhysicalWorkers p scope cur ∧ before.scan.position ≤ cur.scan.position
  have bounded (cur : ApplicationScan) (ok : legal cur) : cur.scan.position ≤ frame.text.length + 1 := by
    change cur.scan.position ≤ scope.text.length + 1
    rw [ok.1.entry.text]
    exact ok.1.entry.bounded
  have advances (cur : ApplicationScan) (ok : legal cur)
      (forward : cur.scan.position < (frame.statement (reader step) cur).scan.position) : legal (frame.statement (reader step) cur) := by
    have rank : (Invocation.mk .statement scope cur).weight file < site.weight file :=
      tail_statement_rank ok.2 ok.1.entry.bounded
    have same : frame.statement (reader step) cur = scan p ⟨.statement, scope, cur⟩ :=
      (ite_eq_left rank).trans (ApplicationScanReader.read_equal lib p ⟨.statement, scope, cur⟩ lengths ok.1)
    rw [same] at forward ⊢
    have pos := Nat.ne_of_gt (Nat.zero_lt_of_lt forward)
    have reached := (scan_result p ⟨.statement, scope, cur⟩ p.layout ok.1.place ok.1.entry ok.1.states pos).1
    have flows := (scan_workers lib p ⟨.statement, scope, cur⟩ lengths ok.1 pos).1
    exact ⟨{ok.1 with entry := reached.entry, states := ok.1.states.forward reached.forward, flow := flows},
      Nat.le_trans ok.2 reached.forward⟩
  have complete := frame.total (reader step) before stop required (legal := legal) ⟨entry, Nat.le_refl _⟩ bounded
    (fun s ok _ _ advance => advances s ok advance)
  rw [ApplicationScanReader.read_eq]
  change ApplicationTail.body.eval (ApplicationTail.functions frame.catalog (reader step) validBody)
    procedures (frame.fuel before) (frame.enter locals before stop required) = some (tail step scope before stop required)
  rw [frame.body_at, complete]
  apply congrArg some
  unfold tail
  change frame.run (reader step) before stop required = if (frame.run (reader step) before stop required).scan.position = 0 then _ else _
  split
  · rename_i zero
    obtain ⟨reads, writes⟩ := tail_masks frame (reader step) stop required complete zero
    let out := frame.run (reader step) before stop required
    exact (congrArg (fun r => {out with reads := r}) reads).trans
      (congrArg (fun w => {out with reads := PackageBindings.emptyStateSet, writes := w}) writes)
  · rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
