module

public import Silver.ScalarControlApplicationFullFlow

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageEffects ApplicationPackageBodies
open Initializers.MainPhysical ConditionNative.Reached ApplicationPackageFrameLayout
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

private theorem full_widened_hidden {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (role : scope.catalog.role = .packageRoutine ∨ scope.catalog.role = .protectedAction) (path : PathFacts.Context) :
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

private theorem full_exit_domain {file p scope before} (entry : OriginalBody.Entry (file := file) p scope before)
    (inside : ActiveFlow) (bounded : inside.path.Bounded) (r : Loop.Result) :
    FlowDomain p scope (Loop.exitFacts scope.ctx before.scan.facts inside r.bounds r.definite) := by
  refine ⟨Ordinary.loop_domain (inside := inside) ⟨entry.compatible, entry.path⟩ bounded, ?_⟩
  intro role
  unfold Loop.exitFacts
  split
  · exact (flow_domain entry).hidden role
  · exact full_widened_hidden entry role _

/-- Loop entry and exit use the full child scanner, with the copied loop
binder layout and the original widening rule for private/global cells. -/
theorem full_loop_flow {file p child scope before} {lib : PhysicalLibrary}
    (s : PhysicalEntry (file := file) lib.toPhysicalWorkers p scope before)
    (lengths : Ordinary.PhysicalLengths p)
    (tails : ∀ r frame, FullTailSound lib.toPhysicalWorkers (p.withLayout frame) child (p.innerScope scope before r))
    (accepted : (Loop.statement .application (p.loopSite scope before) (loopCalls child scope)).scan.position ≠ 0) :
    FullSuccess lib.toPhysicalWorkers p scope before
      (Loop.statement .application (p.loopSite scope before) (loopCalls child scope)) ∧
      before.scan.position < (Loop.statement .application (p.loopSite scope before) (loopCalls child scope)).scan.position := by
  let site := p.loopSite scope before
  let calls := loopCalls child scope
  let out := Loop.statement .application site calls
  obtain ⟨r, source⟩ := Loop.source accepted
  obtain ⟨_, frame, copy⟩ := loop_frame s.place s.entry s.states source.opened
  obtain ⟨_, _, _, permitted, _⟩ := s.entry.loopEntryFrame source.opened (s.place.flow _) (s.place.lengths _)
  have bounds := copy.selected.workerBounds permitted s.entry.model (lengths scope.ctx) s.workers
    s.entry.arrays s.entry.started s.entry.bounded
  let inner := p.innerScope scope before r
  have insideEntry : PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) inner (site.enter r) :=
    ⟨s.place.inner before r frame, copy.entered, s.states.forward (Nat.le_of_lt copy.advanced), s.family,
     site.inner_valid (c := p.native scope) s.entry.model s.context permitted bounds,
     copy.checked.enter_validFlow (c := p.native scope) s.entry.model s.context s.flow bounds⟩
  have next := tails r frame insideEntry source.exit_fields.2.2.2.2
  let inside := calls.run site r
  have domain : FlowDomain p scope out.scan.facts := by
    rw [source.exit_fields.1]
    exact full_exit_domain s.entry inside.scan.facts next.ready.entry.path r
  have bound : out.scan.position ≤ file.prefixBytes.length + 1 := by
    change (Loop.statement .application (p.loopSite scope before) (loopCalls child scope)).scan.position ≤ _
    rw [source.ended]
    exact fixedAfter_result_bound _ _ ";" false (by decide)
  have entry := entry_with_facts s.entry out
    (Nat.le_trans s.entry.started (Nat.le_of_lt source.advanced)) bound domain.reader domain.hidden
  have flow : Predicate.Native.ValidFlow (p.native scope) out.scan.facts := by
    rw [source.exit_fields.1]
    change Predicate.Native.ValidFlow (p.native scope)
      (Loop.exitFacts scope.ctx before.scan.facts inside.scan.facts r.bounds r.definite)
    rw [← s.entry.model]
    exact Loop.exit_validFlow s.context s.flow next.ready.flow.1 r.bounds r.definite
  have flag := source.exit_fields.2.2.2.1.trans (congrArg ApplicationScan.allowProcedureCalls copy.checked.input)
  exact ⟨⟨{s with entry, states := s.states.forward (Nat.le_of_lt source.advanced), flow},
    flag, Nat.le_of_lt source.advanced⟩, source.advanced⟩

def FullStatementSound {file} (w : PhysicalWorkers) (p : OriginalBody file) (step : Reader) (scope : Scope) : Prop :=
  ∀ {before}, PhysicalEntry w p scope before → (step scope before).scan.position ≠ 0 →
    FullSuccess w p scope before (step scope before) ∧ before.scan.position < (step scope before).scan.position

theorem full_tail_flow {file w p step scope before stop required}
    (statements : FullStatementSound (file := file) w p step scope)
    (s : PhysicalEntry w p scope before)
    (positive : (tail step scope before stop required).scan.position ≠ 0) :
    let out := tail step scope before stop required
    FullSuccess w p scope before out ∧ atBodyStop file.prefixBytes out.scan.position stop = true ∧
      (required = true → before.scan.position < out.scan.position) := by
  let out := tail step scope before stop required
  let frame := ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures
  have same : tailFrame scope = frame := by simp only [tailFrame, frame, ApplicationTail.fileFrame, s.entry.text]
  have original : frame.run (reader step) before stop required = out := same ▸ (tail_success positive).symm
  let legal := fun scan : ApplicationScan =>
    PhysicalEntry w p scope scan ∧ scan.allowProcedureCalls = before.allowProcedureCalls ∧
      before.scan.position ≤ scan.scan.position
  have leaf (input result : ApplicationScan) (valid : legal input) (_ : input.scan.position ≠ 0)
      (_ : atBodyStop file.prefixBytes input.scan.position stop = false)
      (scanned : frame.statement (reader step) input = result)
      (advanced : input.scan.position < result.scan.position) : legal result := by
    have called : step scope input = result := by
      change step ⟨file.prefixBytes, scope.ctx, scope.catalog, scope.procedures⟩ input = result at scanned
      rwa [← s.entry.text] at scanned
    rw [← called] at advanced ⊢
    obtain ⟨checked, _⟩ := statements valid.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt advanced))
    exact ⟨checked.ready, checked.flag.trans valid.2.1, Nat.le_trans valid.2.2 checked.forward⟩
  obtain ⟨⟨_, steps, _⟩, stopped, forward, nonempty⟩ := frame.original (reader step) before stop required original positive
  have final := ApplicationTail.reading_preserves steps (valid := legal) ⟨s, rfl, Nat.le_refl _⟩ leaf
  exact ⟨⟨final.1, final.2.1, forward⟩, stopped, nonempty⟩

theorem full_statement_flow {file p child scope} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p)
    (tails : ∀ frame inner, FullTailSound lib.toPhysicalWorkers (p.withLayout frame) child inner) :
    FullStatementSound lib.toPhysicalWorkers p (fullStatement p child) scope := by
  intro before s accepted
  unfold fullStatement at accepted ⊢
  cases selected : select scope before with
  | invalid => rw [selected] at accepted; exact False.elim (accepted rfl)
  | basic => rw [selected] at accepted; exact full_basic_flow s accepted
  | conditional =>
    rw [selected] at accepted
    exact full_conditional_flow s lengths (tails p.layout scope) (selected_conditional_open selected) accepted
  | loop =>
    rw [selected] at accepted
    exact full_loop_flow s lengths (fun r frame => tails frame (p.innerScope scope before r)) accepted

noncomputable def fullTransition {file} (p : OriginalBody file) (sub : Invocation → ApplicationScan)
    (site : Invocation) : ApplicationScan :=
  match site.routine with
  | .statement => fullStatement p (tailOf sub) site.scope site.before
  | .tail stop required => tail (stepOf sub) site.scope site.before stop required

/-- Original-source recursive interpretation of the complete current
Application_Basic, Application_Statement and Application_Tail readers. -/
noncomputable def fullScan {file} (p : OriginalBody file) (site : Invocation) : ApplicationScan :=
  fullTransition p (fun child => if child.weight file < site.weight file then fullScan p child else Basic.invalid child.before) site
termination_by site.weight file

theorem fullScan_eq {file} (p : OriginalBody file) (site : Invocation) :
    fullScan p site = fullTransition p (below file site (fullScan p)) site := by rw [fullScan]; rfl

def FullOutcome {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : Invocation) (out : ApplicationScan) : Prop :=
  FullSuccess w p site.scope site.before out ∧ match site.routine with
  | .statement => site.before.scan.position < out.scan.position
  | .tail stop required => atBodyStop file.prefixBytes out.scan.position stop = true ∧
    (required = true → site.before.scan.position < out.scan.position)

private theorem full_transition_result {file} (lib : PhysicalLibrary) (p : OriginalBody file)
    (run : Invocation → ApplicationScan) (site : Invocation)
    (lengths : Ordinary.PhysicalLengths p)
    (prior : ∀ child frame, PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) child.scope child.before →
      (run child).scan.position ≠ 0 → FullOutcome lib.toPhysicalWorkers (p.withLayout frame) child (run child))
    (frame : FrameLayout) (s : PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) site.scope site.before)
    (accepted : (fullTransition p run site).scan.position ≠ 0) :
    FullOutcome lib.toPhysicalWorkers (p.withLayout frame) site (fullTransition p run site) := by
  cases site with
  | mk routine scope before =>
    cases routine with
    | statement =>
      apply full_statement_flow (p := p.withLayout frame) lib lengths _ s accepted
      intro layout inner input stop required ready positive
      exact (prior ⟨.tail stop required, inner, input⟩ layout ready positive).1
    | tail stop required =>
      apply full_tail_flow _ s accepted
      intro input ready positive
      exact prior ⟨.statement, scope, input⟩ frame ready positive

theorem fullScan_result {file} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (lengths : Ordinary.PhysicalLengths p) (frame : FrameLayout)
    (s : PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) site.scope site.before)
    (accepted : (fullScan p site).scan.position ≠ 0) :
    FullOutcome lib.toPhysicalWorkers (p.withLayout frame) site (fullScan p site) := by
  rw [fullScan_eq] at accepted ⊢
  apply full_transition_result lib p _ site lengths _ frame s accepted
  intro child layout entered positive
  by_cases smaller : child.weight file < site.weight file
  · have same : below file site (fullScan p) child = fullScan p child := ite_eq_left smaller
    rw [same] at positive ⊢
    exact fullScan_result lib p child lengths layout entered positive
  · have dropped : below file site (fullScan p) child = Basic.invalid child.before := ite_eq_right smaller
    rw [dropped] at positive
    exact False.elim (positive rfl)
termination_by site.weight file

noncomputable def fullBody {file} (p : OriginalBody file) (scope : Scope)
    (before : ApplicationScan) (stop : BodyStop) (required : Bool) :=
  fullScan p ⟨.tail stop required, scope, before⟩

theorem fullScan_layout {file} (p : OriginalBody file) (frame : FrameLayout) (site : Invocation) :
    fullScan (p.withLayout frame) site = fullScan p site := by
  rw [fullScan_eq (p.withLayout frame), fullScan_eq p]
  have children : below file site (fullScan (p.withLayout frame)) = below file site (fullScan p) := by
    funext child
    by_cases smaller : child.weight file < site.weight file
    · simp only [below, ite_eq_left smaller]; exact fullScan_layout p frame child
    · simp only [below, ite_eq_right smaller]
  rw [children]
  cases site with
  | mk routine scope before => cases routine <;> rfl
termination_by site.weight file

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
