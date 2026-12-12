module

public import Silver.ProtectedApplicationBasicRebinding
public import Silver.ScalarControlBodyRebinding
public import Silver.ScalarControlApplicationFullScan

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate ApplicationPackages
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

/-- Every current statement branch depends on function declarations only.
Its recursive callbacks remain arbitrary, including callbacks that reject. -/
theorem fullStatement_rebind {file} (p : OriginalBody file) {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) (child : Tail) (scope : Scope) (input : ApplicationScan) :
    fullStatement p child scope input = fullStatement (p.rebind bodies) child scope input := by
  unfold fullStatement
  cases select scope input with
  | invalid => rfl
  | conditional =>
    have arms : armStep p child scope = armStep (p.rebind bodies) child scope := by
      funext state
      unfold armStep readArm
      rw [OriginalBody.condition_declarations same]
    simp only [conditional, arms]
  | loop =>
    let site := p.loopSite scope input
    have found := Loop.read_declarations site .application (same scope.catalog)
    change Loop.statement .application site _ = Loop.statement .application {site with bodies := bodies scope.catalog} _
    simp only [Loop.statement, found]
    cases Loop.read .application {site with bodies := bodies scope.catalog} <;> rfl
  | basic =>
    exact Packages.ProtectedObjects.ApplicationBasic.read_rebind (p.site scope input) same

/-- The complete current recursive scanner preserves every returned field
when the body tables retain their declarations. The source rank and rejection
fallback are unchanged, with no accepted-result or disabled-call premise. -/
theorem fullScan_rebind {file} (p : OriginalBody file) {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) (site : Invocation) :
    fullScan p site = fullScan (p.rebind bodies) site := by
  rw [fullScan_eq p, fullScan_eq (p.rebind bodies)]
  have children : below file site (fullScan p) = below file site (fullScan (p.rebind bodies)) := by
    funext reached
    by_cases lower : reached.weight file < site.weight file
    · unfold below
      simp only [ite_eq_left lower]
      exact fullScan_rebind p same reached
    · unfold below
      simp only [ite_eq_right lower]
  rw [children]
  cases site with
  | mk routine scope input =>
    cases routine with
    | statement => exact fullStatement_rebind p same _ scope input
    | tail => rfl
termination_by site.weight file

theorem fullBody_rebind {file} (p : OriginalBody file) {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) (scope : Scope) (before stop required) :
    fullBody p scope before stop required = fullBody (p.rebind bodies) scope before stop required :=
  fullScan_rebind p same _

/-- Install the semantic table at the reached catalogue while preserving the
actual full application body result on every success and rejection path. -/
theorem fullBody_at_catalog {file} (p : OriginalBody file) (scope : Scope) {semantic}
    (same : SameDeclarations (p.sources.bodies scope.catalog) semantic) (before stop required) :
    fullBody p scope before stop required =
      fullBody (p.rebind (Ordinary.atCatalog p.sources.bodies scope.catalog semantic)) scope before stop required :=
  fullBody_rebind p (Ordinary.atCatalog_agrees same) scope before stop required

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
