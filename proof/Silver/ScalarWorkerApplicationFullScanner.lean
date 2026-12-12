module

public import Silver.ScalarWorkerApplicationScanner
public import Silver.ScalarWorkerApplicationFullArms

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ControlNative
open ApplicationPackages ApplicationPackageBodies ControlNative.Application
open ControlNative.Ordinary (OriginalBody)

private theorem below_result {file} (lib : PhysicalLibrary) (p : OriginalBody file)
    (parent child : Invocation) (frame : Packages.FrameLayout) (lengths : Ordinary.PhysicalLengths p)
    (entry : PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) child.scope child.before)
    (positive : (below file parent (fullScan p) child).scan.position ≠ 0) :
    FullOutcome lib.toPhysicalWorkers (p.withLayout frame) child (below file parent (fullScan p) child) := by
  by_cases smaller : child.weight file < parent.weight file
  · have same : below file parent (fullScan p) child = fullScan p child := ite_eq_left smaller
    rw [same] at positive ⊢
    exact fullScan_result lib p child lengths frame entry positive
  · have same : below file parent (fullScan p) child = Basic.invalid child.before := ite_eq_right smaller
    rw [same] at positive
    exact False.elim (positive rfl)

private theorem full_loop_output {file : OriginalFile} {p : OriginalBody file} {child reference scope before}
    (lib : PhysicalLibrary) (lengths : Ordinary.PhysicalLengths p)
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (children : ∀ r frame, Full.Children lib.toPhysicalWorkers (p.withLayout frame) (p.innerScope scope before r)
      before.scan.position child reference) :
    loopStatement lib.toPhysicalWorkers (p.native scope) .application (p.loopSite scope before) (loopCalls child scope) =
      Loop.statement .application (p.loopSite scope before) (loopCalls reference scope) := by
  let site := p.loopSite scope before
  unfold loopStatement Loop.statement
  rw [loop_from_frame site (p.native scope) s.workers s.entry.model (lengths _) s.entry.started s.entry.bounded]
  cases opened : Loop.read .application site with
  | none => rfl
  | some r =>
    obtain ⟨_, frame, copied⟩ := loop_frame s.place s.entry s.states opened
    obtain ⟨_, _, _, permitted, _⟩ := s.entry.loopEntryFrame opened (s.place.flow _) (s.place.lengths _)
    have bounds := copied.selected.workerBounds permitted s.entry.model (lengths _) s.workers s.entry.arrays
      s.entry.started s.entry.bounded
    let inner := p.innerScope scope before r
    have ready : PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) inner (site.enter r) :=
      ⟨s.place.inner before r frame, copied.entered, s.states.forward (Nat.le_of_lt copied.advanced), s.family,
       site.inner_valid (c := p.native scope) s.entry.model s.context permitted bounds,
       copied.checked.enter_validFlow (c := p.native scope) s.entry.model s.context s.flow bounds⟩
    let finish := fun inside : ApplicationScan =>
      if !Loop.childAllowed before inside .application then Basic.invalid before else
      let out := Loop.ending site r inside
      if out.scan.position ≤ before.scan.position ∨ !validBody scope.text site.ctx out.scan then Basic.invalid before else out
    exact congrArg finish (children r frame (stop := .endOnly) copied.advanced ready)

private theorem full_read_equal_step {file : OriginalFile} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (prior : ∀ (machine : OriginalBody file) (child : Invocation), child.weight file < site.weight file →
      Ordinary.PhysicalLengths machine → PhysicalEntry lib.toPhysicalWorkers machine child.scope child.before →
      read lib.toPhysicalWorkers machine child = fullScan machine child)
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before) :
    read lib.toPhysicalWorkers p site = fullScan p site := by
  rw [read_eq, fullScan_eq]
  obtain ⟨routine, scope, before⟩ := site
  cases routine with
  | tail stop required =>
    let parent : Invocation := ⟨.tail stop required, scope, before⟩
    let frame := tailFrame scope
    let actual := stepOf (below file parent (read lib.toPhysicalWorkers p))
    let reference := stepOf (below file parent (fullScan p))
    let legal := fun cur : ApplicationScan =>
      PhysicalEntry lib.toPhysicalWorkers p scope cur ∧ before.scan.position ≤ cur.scan.position
    have same (cur : ApplicationScan) (h : legal cur) :
        frame.statement (reader actual) cur = frame.statement (reader reference) cur := by
      have rank : (Invocation.mk .statement scope cur).weight file < parent.weight file :=
        tail_statement_rank h.2 h.1.entry.bounded
      change below file parent (read lib.toPhysicalWorkers p) ⟨.statement, scope, cur⟩ =
        below file parent (fullScan p) ⟨.statement, scope, cur⟩
      simp only [Application.below, rank, ↓reduceIte]
      exact prior p ⟨.statement, scope, cur⟩ rank lengths h.1
    have next (cur : ApplicationScan) (h : legal cur)
        (advanced : cur.scan.position < (frame.statement (reader reference) cur).scan.position) :
        legal (frame.statement (reader reference) cur) := by
      have present := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
      have returned := below_result lib p parent ⟨.statement, scope, cur⟩ p.layout lengths h.1 present
      exact ⟨returned.1.ready, Nat.le_trans h.2 returned.1.forward⟩
    have runs := tail_run_at (input := before) (stop := stop) (required := required) (legal := legal)
      ⟨s, Nat.le_refl _⟩ same next
    change tail actual scope before stop required = tail reference scope before stop required
    unfold tail
    rw [show (tailFrame scope).run (reader actual) before stop required = _ from runs]
  | statement =>
    let parent : Invocation := ⟨.statement, scope, before⟩
    let child := tailOf (below file parent (read lib.toPhysicalWorkers p))
    let reference := tailOf (below file parent (fullScan p))
    have tails (frame : Packages.FrameLayout) (nested : Ordinary.Scope) :
        Full.Children lib.toPhysicalWorkers (p.withLayout frame) nested before.scan.position child reference := by
      intro input stop advanced ready
      let call : Invocation := ⟨.tail stop true, nested, input⟩
      have rank : call.weight file < parent.weight file := Invocation.progress advanced ready.entry.bounded
      change below file parent (read lib.toPhysicalWorkers p) call = below file parent (fullScan p) call
      simp only [Application.below, rank, ↓reduceIte]
      exact (prior (p.withLayout frame) call rank lengths ready).trans (fullScan_layout p frame call)
    have sound (frame : Packages.FrameLayout) (nested : Ordinary.Scope) :
        FullTailSound lib.toPhysicalWorkers (p.withLayout frame) reference nested := by
      intro input stop required ready positive
      exact (below_result lib p parent ⟨.tail stop required, nested, input⟩ frame lengths ready positive).1
    change statement lib.toPhysicalWorkers p child scope before = fullStatement p reference scope before
    unfold statement fullStatement
    cases choice : select scope before with
    | invalid => rfl
    | basic =>
      have model := s.entry.scalarFlow
      rw [← s.entry.model] at model
      exact application_basic_from_frame (p.site scope before) s.workers model (lengths _)
        s.entry.started s.entry.bounded
    | loop => exact full_loop_output lib lengths s (fun r frame => tails frame (p.innerScope scope before r))
    | conditional =>
      exact Full.conditional_equal lib lengths s (tails p.layout scope) (sound p.layout scope)
        (selected_conditional_open choice)

/-- Every reached public statement and recursive call agrees with the full
original wrapper. The proof includes protected getters and acquiring calls,
rejection, every branch and loop, and arbitrary physical backing tables. -/
theorem full_read_equal {file : OriginalFile} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before) :
    read lib.toPhysicalWorkers p site = fullScan p site := by
  apply full_read_equal_step lib p site _ lengths s
  intro machine child smaller grammar ready
  exact full_read_equal lib machine child grammar ready
termination_by site.weight file

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader
