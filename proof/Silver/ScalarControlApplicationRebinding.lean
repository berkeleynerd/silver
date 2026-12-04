module

public import Silver.ScalarControlBodyRebinding
public import Silver.ScalarControlApplicationRank

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate ApplicationPackages
open Ordinary (OriginalBody Scope)

private theorem statement_rebind {file} (p : OriginalBody file) {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) (child : Tail) (scope : Scope) (input : ApplicationScan) :
    statement p child scope input = statement (p.rebind bodies) child scope input := by
  unfold statement
  cases select scope input with
  | invalid => rfl
  | conditional =>
    have arms : armStep p child scope = armStep (p.rebind bodies) child scope := by
      funext state
      unfold armStep readArm
      rw [OriginalBody.condition_declarations same]
    simp only [Branch.run, conditional, arms]
  | loop =>
    let site := p.loopSite scope input
    have found := Loop.read_declarations site .application (same scope.catalog)
    change Loop.statement .application site _ = Loop.statement .application {site with bodies := bodies scope.catalog} _
    simp only [Loop.statement, found]
    cases Loop.read .application {site with bodies := bodies scope.catalog} <;> rfl
  | basic =>
    change basic p scope input = basic (p.rebind bodies) scope input
    unfold basic
    rw [show (p.site scope input).read = ((p.rebind bodies).site scope input).read from
      BodyDeclarations.basic same _ _ _ _]

/-- Function evaluation never participates in an application scan. Changing the
bodies while retaining the selected declarations preserves every native field,
including a rejected scanner's returned cursor, flags and masks. -/
theorem scan_rebind {file} (p : OriginalBody file) {bodies} (same : BodyDeclarations.Agree p.sources bodies)
    (site : Invocation) : scan p site = scan (p.rebind bodies) site := by
  rw [scan_eq p, scan_eq (p.rebind bodies)]
  have children : below file site (scan p) = below file site (scan (p.rebind bodies)) := by
    funext reached
    by_cases lower : reached.weight file < site.weight file
    · unfold below
      simp only [ite_eq_left lower]
      exact scan_rebind p same reached
    · unfold below
      simp only [ite_eq_right lower]
  rw [children]
  cases site with
  | mk entry scope input =>
    cases entry with
    | statement => exact statement_rebind p same _ scope input
    | tail => rfl
termination_by site.weight file

/-- Use the semantic bodies at the reached catalogue for every nested statement
without altering the physical Application_Tail result at its original entry. -/
theorem body_at_catalog {file} (p : OriginalBody file) (scope : Scope) {semantic}
    (same : SameDeclarations (p.sources.bodies scope.catalog) semantic) (before stop required) :
    body p scope before stop required =
      body (p.rebind (Ordinary.atCatalog p.sources.bodies scope.catalog semantic)) scope before stop required :=
  scan_rebind p (Ordinary.atCatalog_agrees same) _

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
