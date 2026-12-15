module

public import Silver.ScalarControlOriginalFlow
public import Silver.ScalarControlLoopStatement

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Predicate Compose ApplicationPackages PackageBindings Packages ControlBlocks

attribute [local irreducible] Counted.readBounds Counted.read loopRange loopLowerPosition

theorem Loop.Selected.bounded {file : OriginalFile} {s : Loop.Site file} {h r}
    (selected : Loop.Selected s h r) : r.input.scan.position ≤ file.prefixBytes.length + 1 := by
  cases selected with
  | array =>
    exact fixedAfter_result_bound file.prefixBytes (nameAfter file.prefixBytes
      (skipAt file.prefixBytes (loopLowerPosition file.prefixBytes s.before.scan))) "loop" true (by decide)
  | range =>
    exact fixedAfter_result_bound file.prefixBytes (loopRange file.prefixBytes s.ctx s.before.scan).after
      "loop" true (by decide)
  | counted => exact fixedAfter_result_bound file.prefixBytes s.pair.high.after "loop" true (by decide)

theorem Loop.Site.binder_after {file : OriginalFile} {s : Loop.Site file} {scanner}
    (permitted : s.allowed scanner = true) (limit : s.before.scan.position ≤ file.prefixBytes.length + 1) :
    s.before.scan.position < s.binder.first := by
  have present : s.binder.first ≠ 0 :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp permitted).1).1).1).1).1
  have forToken : fixedAfter file.prefixBytes s.before.scan.position "for" true ≠ 0 := by
    intro missing
    apply present
    simp only [Loop.Site.binder, loopFirst, missing, skipAt, ↓reduceIte]
  exact Nat.lt_of_lt_of_le (Expressions.model_fixed_advances _ _ _ _ limit (by decide) forToken)
    (skipAt_advances _ _ (fixedAfter_result_bound _ _ "for" true (by decide)) present)

theorem Loop.widenedCompatible {names declarations facts}
    (source : ScalarMetadata.OverlayCompatible names declarations facts) :
    ScalarMetadata.OverlayCompatible names declarations (facts.widen names) := by
  have count := source.count
  apply ScalarMetadata.overlayCompatible_of_preserved source ((ActiveFlow.widen_count _ _ count).trans count)
  intro i positive bound immutable _ _
  rw [ActiveFlow.widen_flow_model names declarations facts count]
  simp only [ScalarMetadata.analysis, Integer.Analysis.widen, ScalarExpression.bodyEnvironment_mutability,
    ScalarExpression.mutability, positive, bound, and_self, decide_true, Bool.true_and, immutable,
    Bool.false_eq_true, ↓reduceIte]

private theorem copiedCompatible {names declarations facts} (row : ScalarExpression.Binding)
    (declared : declarations ≤ names.length) (source : ScalarMetadata.OverlayCompatible names declarations facts)
    (path : PathFacts.Context) :
    ScalarMetadata.OverlayCompatible (names ++ [row]) declarations
      {(facts.widen names).append row.bounds with path} := by
  have wide := Loop.widenedCompatible source
  refine ⟨?_, ?_⟩
  · change ((facts.widen names).append row.bounds).count = _
    simp only [ActiveFlow.append_count, wide.count, List.length_append, List.length_singleton]
  · intro i positive _ immutable prefixCount fixed
    have old := Nat.le_trans prefixCount declared
    rw [ScalarExpression.binding_append_old names row i positive old] at immutable fixed ⊢
    have within : i - 1 < (facts.widen names).values.length := by
      have count : (facts.widen names).values.length = names.length := wide.count
      omega
    simpa only [ActiveFlow.append, List.getD_eq_getElem?_getD, List.getElem?_append_left within] using
      wide.immutable i positive old immutable prefixCount fixed

namespace Ordinary

def OriginalBody.loopSite {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) : Loop.Site file :=
  ⟨scope.ctx, scope.catalog, before, p.sources.bodies scope.catalog, p.sources.lengths [] scope.ctx⟩

def OriginalBody.innerScope {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan)
    (r : Loop.Result) : Scope := {scope with ctx := (p.loopSite scope before).inner r}

theorem OriginalBody.Entry.loopCaller {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (localRole : scope.catalog.role ≠ .packageRoutine ∧ scope.catalog.role ≠ .protectedAction)
    (priorStates : scope.catalog.role = .main → ∀ state ∈ scope.catalog.library.states, state.name.first < file.first)
    {r : Loop.Result} (after : before.scan.position < (p.loopSite scope before).binder.first) :
    let inner := p.innerScope scope before r
    ProcedureCallNative.CallerFrame (p.site inner ((p.loopSite scope before).enter r)).procedure p.layout := by
  let s := p.loopSite scope before
  let inner := p.innerScope scope before r
  have ctx := entry.model
  have innerCtx : (p.native inner).model = s.inner r := p.loop_model ctx _
  generalize layoutEq : p.layout = layout
  have outerCaller : ProcedureCallNative.CallerFrame (p.site scope before).procedure layout := layoutEq ▸ entry.caller
  cases outerCaller with
  | main first role own earlier =>
    refine .main (min first file.first) role ?_ (fun state member =>
      Nat.lt_min.mpr ⟨earlier state member, priorStates role state member⟩)
    change ApplicationPackageMain.ScalarsFrom (min first file.first) (p.native inner).model.scalarNames
    rw [innerCtx]
    apply ApplicationPackageMain.ScalarsFrom.append
    · intro row member bare
      change ApplicationPackageMain.ScalarsFrom first (p.native scope).model.scalarNames at own
      rw [ctx] at own
      exact Nat.le_trans (Nat.min_le_left ..) (own row member bare)
    · exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans entry.started (Nat.le_of_lt after))
  | closed role => exact .closed role
  | packageBody _ role _ _ _ => exact False.elim (localRole.1 role)
  | protectedAction _ role _ _ _ => exact False.elim (localRole.2 role)

def OriginalBody.withLayout {file} (p : OriginalBody file) (frame : FrameLayout) : OriginalBody file :=
  {p with layout := frame}

/-- The copied source context and reader domain are independent of how its
slots are addressed. The physical caller supplies the layout for this frame. -/
theorem OriginalBody.Entry.loopEntryFrame {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    {scanner : Loop.Scanner} {r : Loop.Result}
    (opened : Loop.read scanner (p.loopSite scope before) = some r)
    (flow : let c := (p.loopSite scope before).inner r; p.sources.model [] c = c.flow)
    (length : let c := (p.loopSite scope before).inner r
      (p.sources.lengths [] c).Valid c c.flow (p.sources.bodies scope.catalog)) :
    let s := p.loopSite scope before
    let inner := p.innerScope scope before r
    ∃ h, Loop.Selected s h r ∧ Loop.Checks s h r ∧ s.allowed scanner = true ∧ before.scan.position < (s.enter r).scan.position ∧
      s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit ∧
      ∀ frame, ProcedureCallNative.CallerFrame (p.site inner (s.enter r)).procedure frame →
        (p.withLayout frame).Entry inner (s.enter r) := by
  let s := p.loopSite scope before
  let c := s.inner r
  let inner := p.innerScope scope before r
  have readers : (reachedSource file s.ctx s.catalog s.binder s.ctx.flow s.bodies s.lengths).Valid s.ctx s.ctx.flow s.bodies := by
    unfold reachedSource
    exact reachedDepth_valid entry.ready _
  obtain ⟨permitted, advanced, h, selected⟩ := Loop.read_selected readers entry.compatible entry.path entry.started entry.bounded opened
  have space := s.space permitted entry.ready.scalars.size
  have checked := selected.checks entry.mode entry.arrays space
  have scalarReady : ScalarMetadata.ContextReady c.scalarNames c.declarationCount c.elaborating :=
    entry.ready.scalars.append_immutable (s.row r.bounds) rfl space
  have innerReady : ReachedContext (file := file) c c.flow s.bodies (p.sources.lengths [] c) :=
    ⟨entry.ready.original, entry.ready.names, scalarReady, fun a b => c.flow_join a b,
      modelsRefinement_flow c [] scalarReady.size, fun _ => rfl, fun _ _ => rfl, length⟩
  have entered := (checked.entered entry.compatible.count).1
  refine ⟨h, selected, checked, permitted, advanced, space, ?_⟩
  intro frame caller
  refine ⟨entry.text, p.loop_model entry.model _, entry.mode,
    innerReady, flow, entry.arrays, Nat.le_trans entry.started (Nat.le_of_lt advanced),
    selected.bounded, ?_, ?_, entry.flags, entry.locals, entry.library, caller⟩
  · change ScalarMetadata.OverlayCompatible c.scalarNames c.declarationCount (s.enter r).scan.facts
    rw [entered]
    exact copiedCompatible (s.row r.bounds) entry.ready.scalars.count entry.compatible _
  · change (s.enter r).scan.facts.path.Bounded
    rw [entered]
    exact loopContext_bounded entry.path _

/-- The mutable body frame, immutable loop binder, cursor and branch facts
are reconstructed from the selected header. The scalar and length reader
parameters are evaluated in that copied frame. -/
theorem OriginalBody.Entry.loopEntry {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (localRole : scope.catalog.role ≠ .packageRoutine ∧ scope.catalog.role ≠ .protectedAction)
    (priorStates : scope.catalog.role = .main → ∀ state ∈ scope.catalog.library.states, state.name.first < file.first)
    {scanner : Loop.Scanner} {r : Loop.Result}
    (opened : Loop.read scanner (p.loopSite scope before) = some r)
    (flow : let c := (p.loopSite scope before).inner r; p.sources.model [] c = c.flow)
    (length : let c := (p.loopSite scope before).inner r
      (p.sources.lengths [] c).Valid c c.flow (p.sources.bodies scope.catalog)) :
    let s := p.loopSite scope before
    let inner := p.innerScope scope before r
    ∃ h, Loop.Checks s h r ∧ before.scan.position < (s.enter r).scan.position ∧
      s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit ∧ p.Entry inner (s.enter r) := by
  let s := p.loopSite scope before
  obtain ⟨h, _, checked, allowed, advanced, space, next⟩ := entry.loopEntryFrame opened flow length
  exact ⟨h, checked, advanced, space,
    next p.layout (entry.loopCaller localRole priorStates (s.binder_after allowed entry.bounded))⟩

end Ordinary
end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
