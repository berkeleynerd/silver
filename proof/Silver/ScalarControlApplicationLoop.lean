module

public import Silver.ScalarControlApplicationConditional
public import Silver.ScalarControlApplicationLoopFrame

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageFrameLayout ControlBlocks
open Ordinary (OriginalBody Scope)

private theorem widened_ranges {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (role : (scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction)) (path : PathFacts.Context) :
    Hidden file.prefixBytes scope.ctx p.layout
      (scope.ctx.flow {before.scan.facts.widen scope.ctx.scalarNames with path}) := by
  obtain ⟨bound, same, _, fields, _⟩ := package_frame (caller_at entry) role
  intro slot identity global _
  have base := (entry.mode ▸ entry.ready.scalars).toBaseReady
  have physical : (layout bound scope.catalog.library scope.ctx).integers slot = .global identity := same ▸ global
  have mutable := (scalar_global_analysis base.size base.body fields.globalRows physical).2
  rw [ParseContext.flow_withPath]
  have changed : (scope.ctx.flow (before.scan.facts.widen scope.ctx.scalarNames)).scalars slot =
      scope.ctx.analysis.widen (scope.ctx.flow before.scan.facts).scalars slot := by
    have wide := ArrayViews.flow_widen scope.ctx.arrayNames scope.ctx.scalarNames scope.ctx.declarationCount
      before.scan.facts entry.compatible.count base.body
    simpa only [ParseContext.flow, entry.mode, ArrayViews.flow, ArrayFlow.flow, ArrayFlow.ranges,
      ArrayBindings.viewRanges, ArrayBindings.viewElaborating, Bool.false_and, ActiveFlow.model,
      ParseContext.analysis, ArrayViews.analysis] using congrArg (fun f : Flow => f.scalars slot) wide
  exact changed.trans (by simp only [Integer.Analysis.widen, mutable, ite_true])

private theorem exit_domain {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (inside : ActiveFlow) (bounded : inside.path.Bounded) (r : Loop.Result) :
    FlowDomain p scope (Loop.exitFacts scope.ctx before.scan.facts inside r.bounds r.definite) := by
  refine ⟨Ordinary.loop_domain (inside := inside) ⟨entry.compatible, entry.path⟩ bounded, ?_⟩
  intro role
  unfold Loop.exitFacts
  split
  · exact (flow_domain entry).hidden role
  · exact widened_ranges entry role _

/-- Decode the physical application loop in its own copied layout, then
transport its body to the outer layout at the iteration constructor. -/
theorem loop_result {file p child scope before} (family : Family (file := file) p scope)
    (entry : p.Entry scope before) (states : PriorStates scope before)
    (tails : ∀ r frame, TailSound (p.withLayout frame) child (p.innerScope scope before r))
    (accepted : (Loop.statement .application (p.loopSite scope before) (loopCalls child scope)).scan.position ≠ 0) :
    let result := Loop.statement .application (p.loopSite scope before) (loopCalls child scope)
    Success p scope before result ∧ before.scan.position < result.scan.position := by
  let s := p.loopSite scope before
  let out := Loop.statement .application s (loopCalls child scope)
  obtain ⟨r, source⟩ := Loop.source accepted
  obtain ⟨header, frame, copy⟩ := loop_frame family entry states source.opened
  let inner := p.innerScope scope before r
  let inside := (loopCalls child scope).run s r
  have next := tails r frame copy.entered (states.forward (Nat.le_of_lt copy.advanced)) source.exit_fields.2.2.2.2
  obtain ⟨code, read, traits, childTrace⟩ := next.trace.decoded
  let block := Block.iteration (s.inner r) (scope.ctx.scalarNames.length + 1) header code .empty
  have original : Composition file scope.ctx scope.catalog s.bodies p.layout s.lengths before block out :=
    source.composed copy.checked entry.ready.scalars.count copy.space entry.mode (entry.ready.scalars.body entry.mode)
      entry.compatible.count copy.entered.readers (read.relayout copy.agrees)
  have binders : block.LocalBinders p.layout := ⟨copy.binder, traits.2.1.relayout copy.agrees, trivial⟩
  have permission : (s.enter r).allowProcedureCalls = before.allowProcedureCalls := (copy.checked.entered entry.compatible.count).2.1
  have disabled : (before.allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) →
      block.NoProcedures := by
    intro absent
    refine ⟨traits.2.2.1 ?_, trivial⟩
    change (s.enter r).allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])
    rwa [permission]
  have ready : FlowDomain p scope out.scan.facts := by
    rw [source.exit_fields.1]
    exact exit_domain entry inside.scan.facts next.entry.path r
  have bound : out.scan.position ≤ file.prefixBytes.length + 1 := by
    change (Loop.statement .application (p.loopSite scope before) (loopCalls child scope)).scan.position ≤ _
    rw [source.ended]
    exact fixedAfter_result_bound _ _ ";" false (by decide)
  have kept := source.exit_fields.2.2.2.1.trans (congrArg ApplicationScan.allowProcedureCalls copy.checked.input)
  have endMasks : masks out = masks inside := by
    change Masks.mk out.reads out.writes out.directCallees = Masks.mk inside.reads inside.writes inside.directCallees
    rw [show out.reads = inside.reads from source.exit_fields.2.1,
      show out.writes = inside.writes from source.exit_fields.2.2.1,
      show out.directCallees = inside.directCallees from source.exit_callees]
  have trace : MaskTrace file scope.ctx scope.catalog s.bodies (p.sources.lengths []) (masks before) block (masks out) := by
    rw [endMasks]
    exact .iteration copy.checked copy.selected rfl copy.fresh childTrace .empty
  exact ⟨⟨⟨block, original, ⟨⟨⟨s.row r.bounds, rfl⟩, traits.1, trivial⟩, binders, disabled, traits.2.2.2, trivial⟩, trace⟩,
    entry_with_facts entry out (Nat.le_trans entry.started (Nat.le_of_lt source.advanced)) bound ready.reader ready.hidden,
    kept, Nat.le_of_lt source.advanced⟩, source.advanced⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
