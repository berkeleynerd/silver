module

public import Silver.ScalarControlBodyReaders

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Compose Predicate ApplicationPackages

/-- A counted bound reads the same physical cursor, effects and interval
under catalogues with the same first formals and signatures. Every other
loop-header branch reads only the physical context and source. -/
theorem Loop.read_declarations {file : OriginalFile} (s : Loop.Site file) (scanner : Loop.Scanner) {bodies}
    (same : SameDeclarations s.bodies bodies) :
    Loop.read scanner s = Loop.read scanner {s with bodies} := by
  have bound : Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths =
      Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts bodies s.lengths := by
    funext pos
    unfold Counted.read
    rw [NativeInput.callsAt_declarations file s.ctx s.catalog _ _ _ _ same]
  have pair : s.pair = (Loop.Site.mk s.ctx s.catalog s.before bodies s.lengths).pair := by
    unfold Loop.Site.pair Counted.readBounds
    dsimp only
    rw [bound]
    rfl
  unfold Loop.read
  simp only [Loop.Site.countedResult, pair]
  rfl

namespace Ordinary

def OriginalBody.rebind {file} (p : OriginalBody file) (bodies : Visibility.Catalog → Bodies) : OriginalBody file :=
  {p with sources := BodyDeclarations.replace p.sources bodies}

theorem OriginalBody.condition_declarations {file} {p : OriginalBody file} {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) : p.condition = (p.rebind bodies).condition := by
  funext scope pos facts
  exact congrArg (fun (calls : NativeInput.Calls) => calls.boolean pos)
    (NativeInput.callsAt_declarations file scope.ctx scope.catalog NativeInput.ordinary facts _ _ (same scope.catalog))

private theorem readers_rebind {file} {p : OriginalBody file} {bodies} (same : BodyDeclarations.Agree p.sources bodies) (run : BodyReader) :
    p.recursive run = (p.rebind bodies).recursive run := by
  have basic : (fun scope before => (p.site scope before).read) =
      (fun scope before => ((p.rebind bodies).site scope before).read) := by
    funext scope before
    exact BodyDeclarations.basic same _ _ _ _
  unfold OriginalBody.recursive
  rw [OriginalBody.condition_declarations same, basic]

private theorem transition_rebind {file} (p : OriginalBody file) {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) (run : BodyReader) (routine scope before) :
    p.transition run routine scope before = (p.rebind bodies).transition run routine scope before := by
  cases routine with
  | statement | conditional | alternative | tailModel | read =>
    simp only [OriginalBody.transition, readers_rebind same]
  | tail => rfl
  | loopBody =>
    let s := p.loopSite scope before
    have found := Loop.read_declarations s .ordinary (same scope.catalog)
    change Loop.statement .ordinary s _ = Loop.statement .ordinary {s with bodies := bodies scope.catalog} _
    simp only [Loop.statement, found]
    cases opened : Loop.read .ordinary {s with bodies := bodies scope.catalog} <;> rfl

theorem OriginalBody.nativeRead_rebind {file} (p : OriginalBody file) {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) (site : Invocation) :
    p.nativeRead site = (p.rebind bodies).nativeRead site := by
  rw [p.nativeRead_eq, (p.rebind bodies).nativeRead_eq]
  have children : below file site p.nativeRead = below file site (p.rebind bodies).nativeRead := by
    funext routine scope before
    let child : Invocation := ⟨routine, scope, before⟩
    by_cases smaller : child.weight file < site.weight file
    · change (if child.weight file < site.weight file then p.nativeRead child else _) = _
      rw [ite_eq_left smaller]
      exact (p.nativeRead_rebind same child).trans (ite_eq_left smaller).symm
    · exact (ite_eq_right smaller).trans (ite_eq_right smaller).symm
  rw [children]
  exact transition_rebind p same _ site.routine site.scope site.before
termination_by site.weight file

theorem OriginalBody.ordinary_scan_declarations {file} (p : OriginalBody file) {bodies}
    (same : BodyDeclarations.Agree p.sources bodies) (scope before stop required) :
    p.ordinary_scan scope before stop required = (p.rebind bodies).ordinary_scan scope before stop required :=
  p.nativeRead_rebind same _

/-- Replace just the reached semantic body table. Off this catalogue the raw
reader remains its original physical lookup. -/
noncomputable def atCatalog (prior : Visibility.Catalog → Bodies) (selected : Visibility.Catalog)
    (semantic : Bodies) (catalog : Visibility.Catalog) : Bodies := by
  classical
  exact if catalog = selected then semantic else prior catalog

theorem atCatalog_selected (prior selected semantic) : atCatalog prior selected semantic selected = semantic := by
  classical
  unfold atCatalog
  exact ite_eq_left rfl

theorem atCatalog_agrees {file} {sources : ArrayWriteNative.Sources file} {catalog semantic}
    (same : SameDeclarations (sources.bodies catalog) semantic) :
    BodyDeclarations.Agree sources (atCatalog sources.bodies catalog semantic) := by
  intro reached id
  classical
  by_cases selected : reached = catalog
  · subst reached
    rw [atCatalog_selected]
    exact same id
  · rw [atCatalog, ite_eq_right selected]

theorem OriginalBody.scan_at_catalog {file} (p : OriginalBody file) (scope : Scope) {semantic}
    (same : SameDeclarations (p.sources.bodies scope.catalog) semantic) (before stop required) :
    p.ordinary_scan scope before stop required =
      (p.rebind (atCatalog p.sources.bodies scope.catalog semantic)).ordinary_scan scope before stop required :=
  p.ordinary_scan_declarations (atCatalog_agrees same) scope before stop required

end Ordinary
end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
