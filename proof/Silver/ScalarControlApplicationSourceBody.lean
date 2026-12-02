module

public import Silver.ScalarControlApplicationSourceArms

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageBodies ControlBlocks
open Ordinary (OriginalBody Scope)

private theorem source_if {file p scope before} (family : Family (file := file) p scope)
    (entry : p.Entry scope before) (states : PriorStates scope before) (tails : PositiveBodies p scope before.scan.position)
    (selected : select scope before = .conditional) (opening : Keyword.conditional.after scope before ≠ 0)
    (accepted : (conditional p (tailOf (scan p)) scope before).scan.position ≠ 0) :
    let after := conditional p (tailOf (scan p)) scope before
    ∃ code, SourceTree.Trace (sourceStep p) (.statement scope before) code ∧
      SourceBlock p scope before.allowProcedureCalls before after code := by
  let first := firstArm scope before
  let child := tailOf (scan p)
  obtain ⟨result, parsed⟩ := arms_total p child scope first
  dsimp only [first, child] at parsed
  cases result with
  | none =>
    exact False.elim (accepted (by rw [conditional, parsed]; rfl))
  | some finish =>
    have same : conditional p child scope before = closeIf child scope before finish := by
      simp only [child, conditional, parsed]
    have live := same ▸ accepted
    obtain ⟨opened, advanced⟩ := at_keyword entry "if" (by decide) opening
    have start : p.Entry scope first.value := opened
    obtain ⟨suffix, code, traced, source⟩ := (arms_walk parsed).source_blocks family before tails
      (close_source live) (Nat.le_of_lt advanced) start (states.forward (Nat.le_of_lt advanced))
    have node : sourceStatement p scope before = some (.follow (.arms scope first)) := by
      simp only [sourceStatement, selected, parsed, bind, Option.bind_some]
      exact ite_eq_right live
    exact ⟨code, SourceTree.Trace.follow node traced, same.symm ▸
      source.reading before (closeIf child scope before finish) rfl source.joined rfl rfl⟩

private theorem source_loop {file p scope before} (family : Family (file := file) p scope) (entry : p.Entry scope before)
    (states : PriorStates scope before) (selected : select scope before = .loop)
    (children : ∀ r frame, PositiveBodies (p.withLayout frame) (p.innerScope scope before r) before.scan.position)
    (accepted : (Loop.statement .application (p.loopSite scope before) (loopCalls (tailOf (scan p)) scope)).scan.position ≠ 0) :
    let after := Loop.statement .application (p.loopSite scope before) (loopCalls (tailOf (scan p)) scope)
    ∃ code, SourceTree.Trace (sourceStep p) (.statement scope before) code ∧
      SourceBlock p scope before.allowProcedureCalls before after code := by
  let site := p.loopSite scope before
  let calls := loopCalls (tailOf (scan p)) scope
  let after := Loop.statement .application site calls
  obtain ⟨r, source⟩ := Loop.source accepted
  obtain ⟨header, frame, copied⟩ := loop_frame family entry states source.opened
  let inner := p.innerScope scope before r
  let inside := calls.run site r
  have same : body (p.withLayout frame) inner (site.enter r) .endOnly true = inside := scan_layout ..
  have positive : inside.scan.position ≠ 0 := source.exit_fields.2.2.2.2
  obtain ⟨code, trace, original⟩ := children r frame copied.advanced copied.entered
    (states.forward (Nat.le_of_lt copied.advanced)) (same.symm ▸ positive)
  rw [same] at trace original
  have insideTrace : SourceTree.Trace (sourceStep p) (sourceChild p inner (site.enter r) .endOnly) code := by
    change SourceTree.Trace (sourceStep (p.withLayout frame)) (.range inner (site.enter r) inside.scan.position) code at trace
    rw [sourceStep_layout] at trace; exact trace
  let block := Block.iteration (site.inner r) (scope.ctx.scalarNames.length + 1) header code .empty
  have followed : Loop.ending site r inside = after := source.ended.symm
  have safe : ¬ (inside.scan.position = 0 ∨ after.scan.position ≤ before.scan.position ∨ !validBody scope.text scope.ctx after.scan) := by
    have valid : validBody scope.text scope.ctx after.scan = true := source.valid
    rintro (missing | stalled | invalid)
    · exact positive missing
    · exact Nat.not_le_of_gt source.advanced stalled
    · rw [valid] at invalid; contradiction
  have node : sourceStatement p scope before = some (.iteration (site.inner r) (site.ctx.scalarNames.length + 1)
      header (sourceChild p inner (site.enter r) .endOnly)) := by
    simp only [sourceStatement, selected, source.opened, bind, Option.bind_some, copied.selected.header_read]
    change (if inside.scan.position = 0 ∨ (Loop.ending site r inside).scan.position ≤ before.scan.position ∨
      !validBody scope.text scope.ctx (Loop.ending site r inside).scan then _ else _) = _
    rw [followed, ite_eq_right safe]
  have composed : Composition file scope.ctx scope.catalog site.bodies p.layout site.lengths before block after :=
    source.composed copied.checked entry.ready.scalars.count copied.space entry.mode (entry.ready.scalars.body entry.mode)
      entry.compatible.count copied.entered.readers (original.source.relayout copied.agrees)
  have binders : block.LocalBinders p.layout := ⟨copied.binder, original.traits.2.1.relayout copied.agrees, trivial⟩
  have permission : (site.enter r).allowProcedureCalls = before.allowProcedureCalls := (copied.checked.entered entry.compatible.count).2.1
  have disabled : (before.allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) →
      block.NoProcedures := by
    intro absent
    refine ⟨original.traits.2.2.1 ?_, trivial⟩
    change (site.enter r).allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])
    rwa [permission]
  have endMasks : masks after = masks inside := by
    change Masks.mk after.reads after.writes = Masks.mk inside.reads inside.writes
    rw [show after.reads = inside.reads from source.exit_fields.2.1, show after.writes = inside.writes from source.exit_fields.2.2.1]
  refine ⟨block, SourceTree.Trace.iteration node insideTrace, composed,
    ⟨⟨⟨site.row r.bounds, rfl⟩, original.traits.1, trivial⟩, binders, disabled, original.traits.2.2.2, trivial⟩, ?_⟩
  rw [endMasks]
  exact .iteration copied.checked copied.selected rfl copied.fresh original.masks .empty

noncomputable def Invocation.sourceSite {file} (p : OriginalBody file) (site : Invocation) : SourceSite :=
  match site.routine with
  | .statement => .statement site.scope site.before
  | .tail stop required => .range site.scope site.before (body p site.scope site.before stop required).scan.position

private theorem scan_source_step {file} (p : OriginalBody file) (site : Invocation)
    (prior : ∀ (machine : OriginalBody file) (child : Invocation), child.weight file < site.weight file →
      Family machine child.scope → machine.Entry child.scope child.before → PriorStates child.scope child.before →
      (scan machine child).scan.position ≠ 0 → ∃ code, SourceTree.Trace (sourceStep machine) (child.sourceSite machine) code ∧
        SourceBlock machine child.scope child.before.allowProcedureCalls child.before (scan machine child) code)
    (family : Family p site.scope) (entry : p.Entry site.scope site.before) (states : PriorStates site.scope site.before)
    (accepted : (scan p site).scan.position ≠ 0) :
    ∃ code, SourceTree.Trace (sourceStep p) (site.sourceSite p) code ∧
      SourceBlock p site.scope site.before.allowProcedureCalls site.before (scan p site) code := by
  obtain ⟨routine, scope, before⟩ := site
  cases routine with
  | tail stop required =>
    apply source_tail p family entry states _ accepted
    intro current advanced e st
    exact prior p ⟨.statement, scope, current⟩ (tail_statement_rank advanced e.bounded) family e st
  | statement =>
    have step := statement_equation p family entry states
    rw [step] at accepted ⊢
    let child := tailOf (scan p)
    cases choice : select scope before with
    | invalid => exact False.elim (accepted (by rw [statement, choice]; rfl))
    | basic =>
      rw [statement, choice] at accepted ⊢
      exact source_basic entry choice accepted
    | conditional =>
      rw [statement, choice] at accepted ⊢
      have opened : Keyword.conditional.after scope before ≠ 0 := by
        intro z
        simp only [select, z, ne_eq, not_true_eq_false, ite_false] at choice
        split at choice <;> try contradiction
        split at choice <;> contradiction
      apply source_if family entry states _ choice opened accepted
      intro current stop advanced e st
      exact prior p ⟨.tail stop true, scope, current⟩ (Invocation.progress advanced e.bounded) family e st
    | loop =>
      rw [statement, choice] at accepted ⊢
      apply source_loop family entry states choice _ accepted
      intro r frame current stop advanced e st
      exact prior (p.withLayout frame) ⟨.tail stop true, p.innerScope scope before r, current⟩ (Invocation.progress advanced e.bounded) (family.inner before r frame) e st

private theorem scan_source {file} (p : OriginalBody file) (site : Invocation)
    (family : Family p site.scope) (entry : p.Entry site.scope site.before) (states : PriorStates site.scope site.before)
    (accepted : (scan p site).scan.position ≠ 0) :
    ∃ code, SourceTree.Trace (sourceStep p) (site.sourceSite p) code ∧
      SourceBlock p site.scope site.before.allowProcedureCalls site.before (scan p site) code :=
  scan_source_step p site (fun machine child _smaller f e st positive => scan_source machine child f e st positive)
    family entry states accepted
termination_by site.weight file

/-- The ranked original application tail supplies a single source-selected
block with its complete physical control path, semantic composition, lexical
scope and native effect masks. -/
theorem body_source {file} (p : OriginalBody file) {scope before stop required}
    (family : Family p scope) (entry : p.Entry scope before) (states : PriorStates scope before)
    (accepted : (body p scope before stop required).scan.position ≠ 0) :
    let after := body p scope before stop required
    ∃ code, SourceTrace p scope before after code ∧ SourceBlock p scope before.allowProcedureCalls before after code :=
  scan_source p ⟨.tail stop required, scope, before⟩ family entry states accepted

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
