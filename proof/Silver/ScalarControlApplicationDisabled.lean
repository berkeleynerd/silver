module

public import Silver.ScalarControlApplicationFullScan
public import Silver.ScalarControlApplicationTailEquation
public import Silver.ScalarWorkerBasicAcquisition

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate ApplicationPackages Packages.ProtectedObjects
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

private theorem basic_disabled {file} (p : OriginalBody file) (scope : Scope)
    (before : ApplicationScan) (disabled : scope.catalog.allowsProtectedCalls = false) :
    ApplicationBasic.read (p.site scope before) = basic p scope before := by
  have guard : (ApplicationBasic.frame (p.site scope before)).enabled = false := by
    change (scope.catalog.allowsProtectedCalls && decide (scope.catalog.library.protectedObject ≠ {})) = false
    simp only [disabled, Bool.false_and]
  unfold ApplicationBasic.read
  rw [ApplicationBasic.disabled _ _ _ guard]
  change ApplicationBasic.copyBody before (p.site scope before).read = basic p scope before
  have acquisition : (p.site scope before).read.acquiresProtected = before.acquiresProtected :=
    (p.site scope before).read_acquisition
  unfold ApplicationBasic.copyBody basic
  dsimp only
  rw [acquisition]

private theorem statement_disabled {file} (p : OriginalBody file) (left right : Tail)
    (scope : Scope) (before : ApplicationScan)
    (disabled : scope.catalog.allowsProtectedCalls = false)
    (children : ∀ ctx, left {scope with ctx} = right {scope with ctx}) :
    fullStatement p left scope before = statement p right scope before := by
  have current : left scope = right scope := children scope.ctx
  unfold fullStatement statement
  cases select scope before with
  | invalid => rfl
  | basic => exact basic_disabled p scope before disabled
  | conditional =>
    change conditional p left scope before = conditional p right scope before
    have arms : armStep p left scope = armStep p right scope := by
      funext state
      unfold armStep readArm ChildSite.run
      rw [current]
    have close : closeIf left scope before = closeIf right scope before := by
      funext state
      unfold closeIf elseBranch ChildSite.run
      rw [current]
    simp only [conditional, arms, close]
  | loop =>
    have calls : loopCalls left scope = loopCalls right scope := by
      have same : (fun ctx => left {scope with ctx}) = (fun ctx => right {scope with ctx}) :=
        funext children
      unfold loopCalls
      rw [same]
    change Loop.statement .application (p.loopSite scope before) (loopCalls left scope) =
      Loop.statement .application (p.loopSite scope before) (loopCalls right scope)
    rw [calls]

private theorem transition_disabled {file} (p : OriginalBody file)
    (one two : Invocation → ApplicationScan) (site : Invocation)
    (disabled : site.scope.catalog.allowsProtectedCalls = false)
    (children : ∀ child, child.scope.catalog.allowsProtectedCalls = false → one child = two child) :
    fullTransition p one site = transition p two site := by
  cases site with
  | mk routine scope before =>
    cases routine with
    | statement =>
      apply statement_disabled p (tailOf one) (tailOf two) scope before disabled
      intro ctx
      funext input stop required
      exact children ⟨.tail stop required, {scope with ctx}, input⟩ disabled
    | tail stop required =>
      change tail (stepOf one) scope before stop required = tail (stepOf two) scope before stop required
      have same : (tailFrame scope).run (reader (stepOf one)) before stop required =
          (tailFrame scope).run (reader (stepOf two)) before stop required := by
        apply tail_run_at (legal := fun _ => True) trivial
        · intro current _
          exact children ⟨.statement, scope, current⟩ disabled
        · intro _ _ _
          trivial
      unfold tail
      rw [same]

/-- Disabling protected calls in the catalogue specializes the complete
scanner to the ordinary application scanner on every input. Nested tails
retain that catalogue, including inside loops; rejection and rank failures
preserve the same complete return record. -/
theorem fullScan_disabled {file} (p : OriginalBody file) (site : Invocation)
    (disabled : site.scope.catalog.allowsProtectedCalls = false) :
    fullScan p site = scan p site := by
  rw [fullScan_eq, scan_eq]
  apply transition_disabled p _ _ site disabled
  intro child childDisabled
  by_cases smaller : child.weight file < site.weight file
  · simp only [below, ite_eq_left smaller]
    exact fullScan_disabled p child childDisabled
  · simp only [below, ite_eq_right smaller]
termination_by site.weight file

/-- The body specialization needs only the catalogue flag, with no entry,
progress or accepted-result premise. -/
theorem fullBody_disabled {file} (p : OriginalBody file) (scope : Scope)
    (before : ApplicationScan) (stop : BodyStop) (required : Bool)
    (disabled : scope.catalog.allowsProtectedCalls = false) :
    fullBody p scope before stop required = body p scope before stop required :=
  fullScan_disabled p ⟨.tail stop required, scope, before⟩ disabled

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
