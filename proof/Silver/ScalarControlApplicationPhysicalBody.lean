module

public import Silver.ScalarControlApplicationWorkerArms

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate ApplicationPackages ApplicationPackageBodies Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

private theorem worker_if {file p scope before} {lib : PhysicalLibrary}
    (s : PhysicalEntry (file := file) lib.toPhysicalWorkers p scope before) (lengths : Ordinary.PhysicalLengths p)
    (tails : PositiveWorkers lib.toPhysicalWorkers p scope before.scan.position)
    (selected : select scope before = .conditional) (opening : Keyword.conditional.after scope before ≠ 0)
    (accepted : (conditional p (tailOf (scan p)) scope before).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p (.statement scope before) (conditional p (tailOf (scan p)) scope before) := by
  let first := firstArm scope before
  let child := tailOf (scan p)
  obtain ⟨result, parsed⟩ := arms_total p child scope first
  dsimp only [first, child] at parsed
  cases result with
  | none => exact False.elim (accepted (by rw [conditional, parsed]; rfl))
  | some finish =>
    have equal : conditional p child scope before = closeIf child scope before finish := by simp only [child, conditional, parsed]
    have live := equal ▸ accepted
    obtain ⟨opened, advanced⟩ := at_keyword s.entry "if" (by decide) opening
    have start : PhysicalEntry lib.toPhysicalWorkers p scope first.value :=
      {s with entry := opened, states := s.states.forward (Nat.le_of_lt advanced)}
    obtain ⟨flow, next⟩ := (arms_walk parsed).physicalWorkers lengths before tails (close_source live) (Nat.le_of_lt advanced)
      start (fun impossible => nomatch impossible)
    have node : sourceStep p (.statement scope before) = some (.follow (.arms scope first)) := by
      change sourceStatement p scope before = _
      simp only [sourceStatement, selected, parsed, bind, Option.bind_some]
      exact ite_eq_right live
    exact ⟨equal ▸ flow, SourceTree.check_node (step := sourceStep p) s.workers node next⟩

private theorem worker_loop {file p scope before} {lib : PhysicalLibrary}
    (s : PhysicalEntry (file := file) lib.toPhysicalWorkers p scope before) (lengths : Ordinary.PhysicalLengths p)
    (selected : select scope before = .loop)
    (children : ∀ r frame, PositiveWorkers lib.toPhysicalWorkers (p.withLayout frame) (p.innerScope scope before r) before.scan.position)
    (accepted : (Loop.statement .application (p.loopSite scope before) (loopCalls (tailOf (scan p)) scope)).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p (.statement scope before)
      (Loop.statement .application (p.loopSite scope before) (loopCalls (tailOf (scan p)) scope)) := by
  let site := p.loopSite scope before
  let calls := loopCalls (tailOf (scan p)) scope
  let after := Loop.statement .application site calls
  obtain ⟨r, source⟩ := Loop.source accepted
  obtain ⟨header, frame, copied⟩ := loop_frame s.place s.entry s.states source.opened
  obtain ⟨_, _, _, permitted, _⟩ := s.entry.loopEntryFrame source.opened (s.place.flow _) (s.place.lengths _)
  have bounds := copied.selected.workerBounds permitted s.entry.model (lengths scope.ctx) s.workers
    s.entry.arrays s.entry.started s.entry.bounded
  let inner := p.innerScope scope before r
  let inside := calls.run site r
  have entry : PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) inner (site.enter r) :=
    ⟨s.place.inner before r frame, copied.entered, s.states.forward (Nat.le_of_lt copied.advanced), s.family,
     site.inner_valid (c := p.native scope) s.entry.model s.context permitted bounds,
     copied.checked.enter_validFlow (c := p.native scope) s.entry.model s.context s.flow bounds⟩
  have same : body (p.withLayout frame) inner (site.enter r) .endOnly true = inside := scan_layout ..
  have positive : inside.scan.position ≠ 0 := source.exit_fields.2.2.2.2
  obtain ⟨flow, child⟩ := children r frame (stop := .endOnly) copied.advanced entry (same.symm ▸ positive)
  change Predicate.Native.ValidFlow (p.native inner) (body (p.withLayout frame) inner (site.enter r) .endOnly true).scan.facts at flow
  rw [same] at flow
  have followed : Loop.ending site r inside = after := source.ended.symm
  have safe : ¬ (inside.scan.position = 0 ∨ after.scan.position ≤ before.scan.position ∨ !validBody scope.text scope.ctx after.scan) := by
    have valid : validBody scope.text scope.ctx after.scan = true := source.valid
    rintro (missing | stalled | invalid)
    · exact positive missing
    · exact Nat.not_le_of_gt source.advanced stalled
    · rw [valid] at invalid; contradiction
  have node : sourceStep p (.statement scope before) = some (.iteration (site.inner r) (site.ctx.scalarNames.length + 1)
      header (sourceChild p inner (site.enter r) .endOnly)) := by
    change sourceStatement p scope before = _
    simp only [sourceStatement, selected, source.opened, bind, Option.bind_some, copied.selected.header_read]
    change (if inside.scan.position = 0 ∨ (Loop.ending site r inside).scan.position ≤ before.scan.position ∨
      !validBody scope.text scope.ctx (Loop.ending site r inside).scan then _ else _) = _
    rw [followed, ite_eq_right safe]
  refine ⟨?_, SourceTree.check_node (step := sourceStep p) s.workers node ?_⟩
  · change Predicate.Native.ValidFlow (p.native scope) after.scan.facts
    rw [source.exit_fields.1]
    change Predicate.Native.ValidFlow (p.native scope) (Loop.exitFacts scope.ctx before.scan.facts inside.scan.facts r.bounds r.definite)
    rw [← s.entry.model]
    exact Loop.exit_validFlow s.context s.flow flow.1 r.bounds r.definite
  · change SourceTree.CheckedFrom (sourceStep (p.withLayout frame)) (WorkerSite lib.toPhysicalWorkers p)
      (.range inner (site.enter r) (body (p.withLayout frame) inner (site.enter r) .endOnly true).scan.position) at child
    rw [sourceStep_layout, same] at child
    exact child

private theorem scan_workers_step {file} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (prior : ∀ (machine : OriginalBody file) (child : Invocation), child.weight file < site.weight file →
      Ordinary.PhysicalLengths machine → PhysicalEntry lib.toPhysicalWorkers machine child.scope child.before →
      (scan machine child).scan.position ≠ 0 →
      ReturnedWorkers lib.toPhysicalWorkers machine (child.sourceSite machine) (scan machine child))
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before)
    (positive : (scan p site).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p (site.sourceSite p) (scan p site) := by
  obtain ⟨routine, scope, before⟩ := site
  cases routine with
  | tail stop required =>
    apply worker_tail s _ positive
    intro current advanced entry
    dsimp only
    intro ok
    have rank : (Invocation.mk .statement scope current).weight file < (Invocation.mk (.tail stop required) scope before).weight file :=
      tail_statement_rank advanced entry.entry.bounded
    exact prior p ⟨.statement, scope, current⟩ rank lengths entry ok
  | statement =>
    change ReturnedWorkers _ p (.statement scope before) _
    rw [statement_equation p s.place s.entry s.states] at positive ⊢
    cases choice : select scope before with
    | invalid => exact False.elim (positive (by rw [statement, choice]; rfl))
    | basic =>
      rw [statement, choice] at positive ⊢
      exact worker_basic s choice positive
    | conditional =>
      rw [statement, choice] at positive ⊢
      have opened : Keyword.conditional.after scope before ≠ 0 := by
        intro absent
        simp only [select, absent, ne_eq, not_true_eq_false, ite_false] at choice
        split at choice <;> try contradiction
        split at choice <;> contradiction
      apply worker_if s lengths _ choice opened positive
      intro inner stop advanced entry
      dsimp only
      intro ok
      have rank : (Invocation.mk (.tail stop true) scope inner).weight file < (Invocation.mk .statement scope before).weight file :=
        Invocation.progress advanced entry.entry.bounded
      exact prior p ⟨.tail stop true, scope, inner⟩ rank lengths entry ok
    | loop =>
      rw [statement, choice] at positive ⊢
      apply worker_loop s lengths choice _ positive
      intro r frame inner stop advanced entry
      dsimp only
      intro ok
      let scope' := p.innerScope scope before r
      have rank : (Invocation.mk (.tail stop true) scope' inner).weight file < (Invocation.mk .statement scope before).weight file :=
        Invocation.progress advanced entry.entry.bounded
      exact prior (p.withLayout frame) ⟨.tail stop true, scope', inner⟩ rank lengths entry ok

theorem scan_workers {file} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before)
    (positive : (scan p site).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p (site.sourceSite p) (scan p site) :=
  scan_workers_step lib p site
    (fun machine child _smaller sz entry yes => scan_workers lib machine child sz entry yes) lengths s positive
termination_by site.weight file

theorem body_workers {file p scope before stop required} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths p) (entry : PhysicalEntry (file := file) lib.toPhysicalWorkers p scope before)
    (positive : (body p scope before stop required).scan.position ≠ 0) :
    ReturnedWorkers lib.toPhysicalWorkers p (.range scope before (body p scope before stop required).scan.position)
      (body p scope before stop required) :=
  scan_workers lib p ⟨.tail stop required, scope, before⟩ lengths entry positive

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
