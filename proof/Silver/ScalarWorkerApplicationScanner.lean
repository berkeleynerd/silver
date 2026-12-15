module

public import Silver.ScalarWorkerApplicationArms
public import Silver.ScalarWorkerApplicationBasic

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached ControlNative
open ApplicationPackages ApplicationPackageBodies ControlNative.Application
open ControlNative.Ordinary (OriginalBody)

/- Retained agreement for the earlier fallback-only semantic scanner. This
is not the current Application_Basic implementation or its public caller. -/
namespace Fallback

def statement {file} (w : PhysicalWorkers) (p : OriginalBody file) (child : ControlNative.Application.Tail) (scope : Ordinary.Scope)
    (before : ApplicationScan) : ApplicationScan :=
  match select scope before with
  | .invalid => Basic.invalid before
  | .conditional => conditional w p child scope before
  | .loop => loopStatement w (p.native scope) .application (p.loopSite scope before) (loopCalls child scope)
  | .basic =>
    let raw := basicRead w (p.site scope before)
    {raw with allowProcedureCalls := before.allowProcedureCalls}

def transition {file} (w : PhysicalWorkers) (p : OriginalBody file) (sub : Invocation → ApplicationScan)
    (site : Invocation) : ApplicationScan :=
  match site.routine with
  | .statement => statement w p (tailOf sub) site.scope site.before
  | .tail stop required => tail (stepOf sub) site.scope site.before stop required

/-- The package worker does not take a proof-time allocation of local/global
slots. Its recursive calls retain the physical parser's root and source
operands while extending the active scalar bindings inside a loop. -/
noncomputable def ranked {file : OriginalFile} (w : PhysicalWorkers) (root : Predicate.Native.Context)
    (sources : ArrayWriteNative.Sources file) (site : Invocation) : ApplicationScan :=
  transition w ⟨root, sources, localLayout⟩ (fun child =>
    if child.weight file < site.weight file then ranked w root sources child else Basic.invalid child.before) site
termination_by site.weight file

noncomputable def read {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : Invocation) : ApplicationScan :=
  ranked w p.root p.sources site

theorem read_eq {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : Invocation) :
    read w p site = transition w p (below file site (read w p)) site := by
  unfold read
  rw [ranked]
  cases site with
  | mk routine scope before => cases routine <;> rfl

private theorem loop_output {file : OriginalFile} {p : OriginalBody file} {child scope before}
    (lib : PhysicalLibrary) (lengths : Ordinary.PhysicalLengths p)
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (children : ∀ r frame, Children lib.toPhysicalWorkers (p.withLayout frame) (p.innerScope scope before r)
      before.scan.position child) :
    loopStatement lib.toPhysicalWorkers (p.native scope) .application (p.loopSite scope before) (loopCalls child scope) =
      Loop.statement .application (p.loopSite scope before) (loopCalls (tailOf (ControlNative.Application.scan p)) scope) := by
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
    have equal := (children r frame (stop := .endOnly) copied.advanced ready).trans (scan_layout ..)
    let finish := fun inside : ApplicationScan =>
      if !Loop.childAllowed before inside .application then Basic.invalid before else
      let out := Loop.ending site r inside
      if out.scan.position ≤ before.scan.position ∨ !validBody scope.text site.ctx out.scan then Basic.invalid before else out
    exact congrArg finish equal

private theorem read_equal_step {file : OriginalFile} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (prior : ∀ (machine : OriginalBody file) (child : Invocation), child.weight file < site.weight file →
      Ordinary.PhysicalLengths machine → PhysicalEntry lib.toPhysicalWorkers machine child.scope child.before →
      read lib.toPhysicalWorkers machine child = ControlNative.Application.scan machine child)
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before) :
    read lib.toPhysicalWorkers p site = ControlNative.Application.scan p site := by
  rw [read_eq]
  obtain ⟨routine, scope, before⟩ := site
  cases routine with
  | tail stop required =>
    change tail (stepOf (below file ⟨.tail stop required, scope, before⟩ (read lib.toPhysicalWorkers p)))
      scope before stop required = body p scope before stop required
    rw [body_equation p s.place s.entry s.states]
    let site : Invocation := ⟨.tail stop required, scope, before⟩
    let frame := tailFrame scope
    let actual := stepOf (below file site (read lib.toPhysicalWorkers p))
    let reference := stepOf (ControlNative.Application.scan p)
    let legal := fun cur : ApplicationScan =>
      PhysicalEntry lib.toPhysicalWorkers p scope cur ∧ before.scan.position ≤ cur.scan.position
    have same (cur : ApplicationScan) (h : legal cur) :
        frame.statement (reader actual) cur = frame.statement (reader reference) cur := by
      have rank : (Invocation.mk .statement scope cur).weight file < site.weight file :=
        tail_statement_rank h.2 h.1.entry.bounded
      exact (ite_eq_left rank).trans (prior p ⟨.statement, scope, cur⟩ rank lengths h.1)
    have next (cur : ApplicationScan) (h : legal cur) (advanced : cur.scan.position < (frame.statement (reader reference) cur).scan.position) :
        legal (frame.statement (reader reference) cur) := by
      have present := Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
      have returned := (scan_result p ⟨.statement, scope, cur⟩ p.layout s.place h.1.entry h.1.states present).1
      have flow := (scan_workers lib p ⟨.statement, scope, cur⟩ lengths h.1 present).1
      exact ⟨{h.1 with entry := returned.entry, states := h.1.states.forward returned.forward, flow},
        Nat.le_trans h.2 returned.forward⟩
    have runs := tail_run_at (input := before) (stop := stop) (required := required) (legal := legal)
      ⟨s, Nat.le_refl _⟩ same next
    unfold tail
    rw [show (tailFrame scope).run (reader actual) before stop required = _ from runs]
  | statement =>
    let parent : Invocation := ⟨.statement, scope, before⟩
    let child := tailOf (below file parent (read lib.toPhysicalWorkers p))
    have tails (frame : Packages.FrameLayout) (nested : Ordinary.Scope) :
        Children lib.toPhysicalWorkers (p.withLayout frame) nested before.scan.position child := by
      intro input stop advanced ready
      let call : Invocation := ⟨.tail stop true, nested, input⟩
      have rank : call.weight file < parent.weight file := Invocation.progress advanced ready.entry.bounded
      exact (ite_eq_left rank).trans (prior (p.withLayout frame) call rank lengths ready)
    rw [statement_equation p s.place s.entry s.states]
    change statement lib.toPhysicalWorkers p child scope before = Application.statement p _ scope before
    unfold statement Application.statement
    cases choice : select scope before with
    | invalid => rfl
    | basic =>
      have model := s.entry.scalarFlow
      rw [← s.entry.model] at model
      have leaf := basic_from_frame (p.site scope before) s.workers model (lengths _) s.entry.started s.entry.bounded
      exact congrArg (fun raw : ApplicationScan => {raw with allowProcedureCalls := before.allowProcedureCalls}) leaf
    | loop => exact loop_output lib lengths s (fun r frame => tails frame (p.innerScope scope before r))
    | conditional =>
      have opened : Keyword.conditional.after scope before ≠ 0 := selected_conditional_open choice
      exact conditional_equal lib lengths s (tails p.layout scope) opened

/-- Every source-selected guard, basic statement, counted header and child
returns the same complete scan under the actual worker callbacks. -/
theorem read_equal {file : OriginalFile} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before) :
    read lib.toPhysicalWorkers p site = ControlNative.Application.scan p site := by
  apply read_equal_step lib p site _ lengths s
  intro machine child smaller grammar ready
  exact read_equal lib machine child grammar ready
termination_by site.weight file

end Fallback

/-- The actual application statement invokes the full getter/procedure/basic
wrapper. Every recursive child below uses this same statement definition. -/
def statement {file} (w : PhysicalWorkers) (p : OriginalBody file) (child : ControlNative.Application.Tail)
    (scope : Ordinary.Scope) (before : ApplicationScan) : ApplicationScan :=
  match select scope before with
  | .invalid => Basic.invalid before
  | .conditional => conditional w p child scope before
  | .loop => loopStatement w (p.native scope) .application (p.loopSite scope before) (loopCalls child scope)
  | .basic => applicationBasicRead w (p.site scope before)

def transition {file} (w : PhysicalWorkers) (p : OriginalBody file) (sub : Invocation → ApplicationScan)
    (site : Invocation) : ApplicationScan :=
  match site.routine with
  | .statement => statement w p (tailOf sub) site.scope site.before
  | .tail stop required => tail (stepOf sub) site.scope site.before stop required

noncomputable def ranked {file : OriginalFile} (w : PhysicalWorkers) (root : Predicate.Native.Context)
    (sources : ArrayWriteNative.Sources file) (site : Invocation) : ApplicationScan :=
  transition w ⟨root, sources, localLayout⟩ (fun child =>
    if child.weight file < site.weight file then ranked w root sources child else Basic.invalid child.before) site
termination_by site.weight file

noncomputable def read {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : Invocation) : ApplicationScan :=
  ranked w p.root p.sources site

theorem read_eq {file} (w : PhysicalWorkers) (p : OriginalBody file) (site : Invocation) :
    read w p site = transition w p (below file site (read w p)) site := by
  unfold read
  rw [ranked]
  cases site with
  | mk routine scope before => cases routine <;> rfl

/-- The selected public caller agrees with the complete original wrapper on
the same native entry domain, independently of whether that wrapper accepts. -/
theorem statement_basic {file} (lib : PhysicalLibrary) (p : OriginalBody file)
    (child : ControlNative.Application.Tail) (scope : Ordinary.Scope) (before : ApplicationScan)
    (lengths : Ordinary.PhysicalLengths p) (entry : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (selected : select scope before = .basic) :
    statement lib.toPhysicalWorkers p child scope before =
      Packages.ProtectedObjects.ApplicationBasic.read (p.site scope before) := by
  rw [statement, selected]
  have model := entry.entry.scalarFlow
  rw [← entry.entry.model] at model
  exact application_basic_from_frame (p.site scope before) entry.workers model (lengths _)
    entry.entry.started entry.entry.bounded

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.ApplicationScanReader
