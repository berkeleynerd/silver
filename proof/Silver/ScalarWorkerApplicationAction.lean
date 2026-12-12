module

public import Silver.ScalarWorkerApplicationScanner
public import Silver.ProtectedApplicationBasicAction

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached ControlNative
open ApplicationPackages ApplicationPackageBodies Application
open ScalarFunctions.ExpressionFunctions

/-- The exact package-header catalogue selects Basic_Body. The full physical
fallback preserves the enclosing acquisition field even when it rejects. -/
theorem action_basic_fallback {file} (workers : PhysicalWorkers) (site : BasicStatement.Site file)
    (header : PackageHeader) (locked : header.inAction = true) (catalog : site.catalog = header.catalog) :
    applicationBasicRead workers site =
      {basicRead workers site with allowProcedureCalls := site.before.allowProcedureCalls} := by
  have same : Packages.ProtectedObjects.ApplicationBasic.frame site =
      {Packages.ProtectedObjects.ApplicationBasic.frame site with catalog := header.catalog} := by
    rw [← catalog]
    rfl
  unfold applicationBasicRead
  rw [same, Packages.ProtectedObjects.ApplicationBasic.action_catalog header locked]
  change {basicRead workers site with
    allowProcedureCalls := site.before.allowProcedureCalls,
    acquiresProtected := site.before.acquiresProtected} = _
  rw [← basicRead_acquisition workers site]

private theorem tail_scope_congr (left right : Reader) (scope : Ordinary.Scope) (before : ApplicationScan)
    (stop : BodyStop) (required : Bool) (same : ∀ current, left scope current = right scope current) :
    tail left scope before stop required = tail right scope before stop required := by
  have steps : (tailFrame scope).transition (reader left) stop required =
      (tailFrame scope).transition (reader right) stop required := by
    funext state
    simp only [ApplicationTail.Frame.transition, ApplicationPackageBodies.Tail.reader, tailStep,
      ApplicationTail.calls, ApplicationTail.Frame.invocation, tailFrame, reader, same]
    rfl
  have runs : (tailFrame scope).run (reader left) before stop required =
      (tailFrame scope).run (reader right) before stop required := by
    simp only [ApplicationTail.Frame.run, steps]
  unfold tail
  rw [runs]

private theorem conditional_scope_congr {file} (workers : PhysicalWorkers) (p : Ordinary.OriginalBody file)
    (left right : Tail) (scope : Ordinary.Scope) (before : ApplicationScan)
    (same : ∀ current stop required, left scope current stop required = right scope current stop required) :
    conditional workers p left scope before = conditional workers p right scope before := by
  have steps : stepWith (condition workers p) left scope = stepWith (condition workers p) right scope := by
    funext state
    simp only [stepWith, readWith, ChildSite.run, same]
    rfl
  have endings (state : Statement.Arms) : closeIf left scope before state = closeIf right scope before state := by
    simp only [closeIf, elseBranch, ChildSite.run, same]
    rfl
  simp only [conditional, steps, endings]

private theorem action_fallback_step {file} (workers : PhysicalWorkers) (p : Ordinary.OriginalBody file)
    (site : Invocation) (header : PackageHeader) (locked : header.inAction = true)
    (prior : ∀ child : Invocation, child.weight file < site.weight file → child.scope.catalog = header.catalog →
      read workers p child = Fallback.read workers p child)
    (catalog : site.scope.catalog = header.catalog) :
    read workers p site = Fallback.read workers p site := by
  rw [read_eq, Fallback.read_eq]
  have calls (routine : Routine) (current : ApplicationScan) :
      Application.below file site (read workers p) ⟨routine, site.scope, current⟩ =
        Application.below file site (Fallback.read workers p) ⟨routine, site.scope, current⟩ := by
    unfold Application.below
    split
    · exact prior _ ‹_› catalog
    · rfl
  obtain ⟨routine, scope, before⟩ := site
  have role : scope.catalog.role = .protectedAction := by
    rw [catalog]
    simp only [PackageHeader.catalog, locked, ↓reduceIte]
  cases routine with
  | tail stop required =>
    exact tail_scope_congr _ _ scope before stop required (calls .statement)
  | statement =>
    change statement workers p _ scope before = Fallback.statement workers p _ scope before
    unfold statement Fallback.statement
    cases selected : select scope before with
    | invalid => rfl
    | basic => exact action_basic_fallback workers _ header locked catalog
    | loop => exact False.elim ((selected_loop_ordinary selected) role)
    | conditional =>
      exact conditional_scope_congr workers p _ _ scope before
        (fun current stop required => calls (.tail stop required) current)

/-- The complete public recursive action scanner specializes to the ordinary
scanner through the actual source header. This equality covers arbitrary
physical callbacks, zero/rejected cursors and both acquisition values. -/
theorem action_fallback {file} (workers : PhysicalWorkers) (p : Ordinary.OriginalBody file)
    (site : Invocation) (header : PackageHeader) (locked : header.inAction = true)
    (catalog : site.scope.catalog = header.catalog) :
    read workers p site = Fallback.read workers p site := by
  apply action_fallback_step workers p site header locked _ catalog
  intro child smaller selected
  exact action_fallback workers p child header locked selected
termination_by site.weight file

/-- Current public action calls therefore have the existing original source
composition on the unchanged complete native entry domain. -/
theorem action_read_equal {file} (library : PhysicalLibrary) (p : Ordinary.OriginalBody file)
    (site : Invocation) (header : PackageHeader) (locked : header.inAction = true)
    (catalog : site.scope.catalog = header.catalog) (lengths : Ordinary.PhysicalLengths p)
    (entry : PhysicalEntry library.toPhysicalWorkers p site.scope site.before) :
    read library.toPhysicalWorkers p site = Application.scan p site :=
  (action_fallback library.toPhysicalWorkers p site header locked catalog).trans
    (Fallback.read_equal library p site lengths entry)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader
