module

public import Silver.ScalarWorkerApplicationStatementSource
public import Silver.ScalarWorkerApplicationBounds

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
open Compose Predicate ConditionNative.Reached ApplicationPackages ApplicationPackageBodies ApplicationNative
open Initializers.MainPhysical Initializers.MainPhysical.WorkerScanner

private theorem returned_masks (frame : ApplicationTail.Frame) (read : ApplicationTail.Reader)
    (stop : BodyStop) (required : Bool) {state : TailState} {out : ApplicationScan}
    (returned : frame.transition read stop required state = .returned out) (zero : out.scan.position = 0) :
    out.reads = PackageBindings.emptyStateSet ∧ out.writes = PackageBindings.emptyStateSet ∧
      out.watchedObject = false ∧ out.queriesValidity = false ∧ out.directCallees = PackageBindings.emptyRoutineSet := by
  unfold ApplicationTail.Frame.transition Tail.reader tailStep at returned
  split at returned
  · dsimp only at returned
    split at returned
    · cases returned
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · contradiction
  · split at returned
    · cases returned
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rename_i healthy
      cases returned
      exact False.elim (healthy (Or.inl zero))

private theorem tail_masks (frame : ApplicationTail.Frame) (read : ApplicationTail.Reader)
    (stop : BodyStop) (required : Bool) {state : TailState} {fuel : Nat} {out : ApplicationScan}
    (found : tailFuel (frame.transition read stop required) fuel state = some out) (zero : out.scan.position = 0) :
    out.reads = PackageBindings.emptyStateSet ∧ out.writes = PackageBindings.emptyStateSet ∧
      out.watchedObject = false ∧ out.queriesValidity = false ∧ out.directCallees = PackageBindings.emptyRoutineSet := by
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

/-- At each reached cursor the recursive guard selects the actual statement
call. Strict source progress supplies the lower bound; no extra rejection is
introduced by the proof's recursive rank. -/
theorem tailStatement_at {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file)
    (scope : Ordinary.Scope) (before current : ApplicationScan) (stop : BodyStop) (required : Bool)
    (advanced : before.scan.position ≤ current.scan.position)
    (bounded : current.scan.position ≤ file.prefixBytes.length + 1) :
    (tailFrame scope).statement (tailStatement w p scope before stop required) current =
      ApplicationScanReader.read w p ⟨.statement, scope, current⟩ :=
  ite_eq_left (tail_statement_rank advanced bounded)

/-- Executing the source-checked Application_Tail command tree returns the
whole physical result. Failed statements, zero input, a missing required body
and termination at every stop use the same callback and retain both masks. -/
theorem tail_execution_bounded {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file)
    (scope : Ordinary.Scope) (before : ApplicationScan) (stop : BodyStop) (required : Bool)
    (text : scope.text = file.prefixBytes) (initial : before.scan.position ≤ file.prefixBytes.length + 1)
    (procedures : Statements.Procedures) (locals : Locals) :
    let frame := tailFrame scope
    ApplicationTail.body.eval (ApplicationTail.functions scope.catalog (tailStatement w p scope before stop required) validBody)
        procedures (frame.fuel before) (frame.enter locals before stop required) =
      some (ApplicationScanReader.read w p ⟨.tail stop required, scope, before⟩) := by
  let site := (⟨.tail stop required, scope, before⟩ : Invocation)
  let step := stepOf (below file site (ApplicationScanReader.read w p))
  let frame := tailFrame scope
  let legal := fun cur : ApplicationScan =>
    before.scan.position ≤ cur.scan.position ∧ cur.scan.position ≤ file.prefixBytes.length + 1
  have bounded (cur : ApplicationScan) (ok : legal cur) : cur.scan.position ≤ frame.text.length + 1 := by
    change cur.scan.position ≤ scope.text.length + 1
    rw [text]
    exact ok.2
  have advances (cur : ApplicationScan) (ok : legal cur)
      (forward : cur.scan.position < (frame.statement (reader step) cur).scan.position) :
      legal (frame.statement (reader step) cur) := by
    have same : frame.statement (reader step) cur = ApplicationScanReader.read w p ⟨.statement, scope, cur⟩ :=
      tailStatement_at w p scope before cur stop required ok.1 ok.2
    refine ⟨Nat.le_trans ok.1 (Nat.le_of_lt forward), ?_⟩
    rw [same]
    exact ApplicationScanReader.read_statement_bound w p scope cur text
  have complete := frame.total (reader step) before stop required (legal := legal) ⟨Nat.le_refl _, initial⟩ bounded
    (fun s ok _ _ forward => advances s ok forward)
  rw [ApplicationScanReader.read_eq]
  change ApplicationTail.body.eval (ApplicationTail.functions frame.catalog (reader step) validBody)
    procedures (frame.fuel before) (frame.enter locals before stop required) = some (tail step scope before stop required)
  rw [frame.body_at, complete]
  apply congrArg some
  unfold tail
  change frame.run (reader step) before stop required = if (frame.run (reader step) before stop required).scan.position = 0 then _ else _
  split
  · rename_i zero
    obtain ⟨reads, writes, watched, queries, callees⟩ := tail_masks frame (reader step) stop required complete zero
    change frame.run (reader step) before stop required =
      {frame.run (reader step) before stop required with
        reads := PackageBindings.emptyStateSet, writes := PackageBindings.emptyStateSet,
        watchedObject := false, queriesValidity := false, directCallees := PackageBindings.emptyRoutineSet}
    generalize frame.run (reader step) before stop required = out at reads writes watched queries callees ⊢
    cases out
    cases reads
    cases writes
    cases watched
    cases queries
    cases callees
    rfl
  · rfl

/-- The existing public native-entry interface supplies the source and cursor
bounds. Complete source execution uses the actual physical callback, without
an equality to the earlier fallback-only semantic scanner. -/
theorem tail_execution {file} (lib : PhysicalLibrary) (p : Ordinary.OriginalBody file)
    (_lengths : Ordinary.PhysicalLengths p) (scope : Ordinary.Scope) (before : ApplicationScan)
    (stop : BodyStop) (required : Bool) (entry : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (procedures : Statements.Procedures) (locals : Locals) :
    let frame := tailFrame scope
    ApplicationTail.body.eval (ApplicationTail.functions scope.catalog (tailStatement lib.toPhysicalWorkers p scope before stop required) validBody)
        procedures (frame.fuel before) (frame.enter locals before stop required) =
      some (ApplicationScanReader.read lib.toPhysicalWorkers p ⟨.tail stop required, scope, before⟩) :=
  tail_execution_bounded lib.toPhysicalWorkers p scope before stop required entry.entry.text entry.entry.bounded procedures locals

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
