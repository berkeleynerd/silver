module

public import Silver.ScalarControlApplicationFullSourceArms
public import Silver.ScalarControlApplicationFullStatementEquation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageBodies ControlBlocks
open Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

private theorem full_source_if {file p scope before} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p) (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (tails : FullPositiveBodies lib.toPhysicalWorkers p scope before.scan.position)
    (selected : select scope before = .conditional) (opening : Keyword.conditional.after scope before ≠ 0)
    (accepted : (conditional p (tailOf (fullScan p)) scope before).scan.position ≠ 0) :
    let after := conditional p (tailOf (fullScan p)) scope before
    ∃ code, FullCheckedTrace lib.toPhysicalWorkers p (.statement scope before) code ∧
      FullSourceBlock p scope before.allowProcedureCalls before after code := by
  let first := firstArm scope before
  let child := tailOf (fullScan p)
  obtain ⟨result, parsed⟩ := arms_total p child scope first
  dsimp only [first, child] at parsed
  cases result with
  | none => exact False.elim (accepted (by rw [conditional, parsed]; rfl))
  | some finish =>
    have same : conditional p child scope before = closeIf child scope before finish := by
      simp only [child, conditional, parsed]
    have live := same ▸ accepted
    obtain ⟨opened, advanced⟩ := at_keyword s.entry "if" (by decide) opening
    have start : PhysicalEntry lib.toPhysicalWorkers p scope first.value :=
      {s with entry := opened, states := s.states.forward (Nat.le_of_lt advanced)}
    obtain ⟨suffix, code, traced, source⟩ := (arms_walk parsed).full_source_blocks lib lengths before tails
      (close_source live) (Nat.le_of_lt advanced) start
    have node : fullSourceStatement p scope before = some (.follow (.arms scope first)) := by
      simp only [fullSourceStatement, selected, parsed, bind, Option.bind_some]
      exact ite_eq_right live
    exact ⟨code, SourceTree.CheckedTrace.follow s.workers node traced, same.symm ▸
      source.reading before (closeIf child scope before finish) rfl source.joined rfl rfl⟩

private theorem full_source_loop {file p scope before} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p) (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (selected : select scope before = .loop)
    (children : ∀ r frame,
      FullPositiveBodies lib.toPhysicalWorkers (p.withLayout frame) (p.innerScope scope before r) before.scan.position)
    (accepted : (Loop.statement .application (p.loopSite scope before) (loopCalls (tailOf (fullScan p)) scope)).scan.position ≠ 0) :
    let after := Loop.statement .application (p.loopSite scope before) (loopCalls (tailOf (fullScan p)) scope)
    ∃ code, FullCheckedTrace lib.toPhysicalWorkers p (.statement scope before) code ∧
      FullSourceBlock p scope before.allowProcedureCalls before after code := by
  let site := p.loopSite scope before
  let calls := loopCalls (tailOf (fullScan p)) scope
  let after := Loop.statement .application site calls
  obtain ⟨r, source⟩ := Loop.source accepted
  obtain ⟨header, frame, copied⟩ := loop_frame s.place s.entry s.states source.opened
  obtain ⟨_, _, _, permitted, _⟩ := s.entry.loopEntryFrame source.opened (s.place.flow _) (s.place.lengths _)
  have bounds := copied.selected.workerBounds permitted s.entry.model (lengths scope.ctx) s.workers
    s.entry.arrays s.entry.started s.entry.bounded
  let inner := p.innerScope scope before r
  let inside := calls.run site r
  have insideEntry : PhysicalEntry lib.toPhysicalWorkers (p.withLayout frame) inner (site.enter r) :=
    ⟨s.place.inner before r frame, copied.entered, s.states.forward (Nat.le_of_lt copied.advanced), s.family,
      site.inner_valid (c := p.native scope) s.entry.model s.context permitted bounds,
      copied.checked.enter_validFlow (c := p.native scope) s.entry.model s.context s.flow bounds⟩
  have same : fullBody (p.withLayout frame) inner (site.enter r) .endOnly true = inside := fullScan_layout ..
  have positive : inside.scan.position ≠ 0 := source.exit_fields.2.2.2.2
  obtain ⟨code, trace, original⟩ := children r frame copied.advanced insideEntry (same.symm ▸ positive)
  rw [same] at trace original
  have insideTrace : FullCheckedTrace lib.toPhysicalWorkers p (fullSourceChild p inner (site.enter r) .endOnly) code := by
    change SourceTree.CheckedTrace (fullSourceStep (p.withLayout frame)) (WorkerSite lib.toPhysicalWorkers p)
      (.range inner (site.enter r) inside.scan.position) code at trace
    rw [fullSourceStep_layout] at trace
    exact trace
  let block := Block.iteration (site.inner r) (scope.ctx.scalarNames.length + 1) header code .empty
  have followed : Loop.ending site r inside = after := source.ended.symm
  have safe : ¬ (inside.scan.position = 0 ∨ after.scan.position ≤ before.scan.position ∨ !validBody scope.text scope.ctx after.scan) := by
    have valid : validBody scope.text scope.ctx after.scan = true := source.valid
    rintro (missing | stalled | invalid)
    · exact positive missing
    · exact Nat.not_le_of_gt source.advanced stalled
    · rw [valid] at invalid; contradiction
  have node : fullSourceStatement p scope before =
      some (.iteration (site.inner r) (site.ctx.scalarNames.length + 1) header (fullSourceChild p inner (site.enter r) .endOnly)) := by
    simp only [fullSourceStatement, selected, source.opened, bind, Option.bind_some, copied.selected.header_read]
    change (if inside.scan.position = 0 ∨ (Loop.ending site r inside).scan.position ≤ before.scan.position ∨
      !validBody scope.text scope.ctx (Loop.ending site r inside).scan then _ else _) = _
    rw [followed, ite_eq_right safe]
  have composed : Full.Composition file scope.ctx scope.catalog site.bodies p.layout site.lengths before block after :=
    source.full_composed copied.checked s.entry.ready.scalars.count copied.space s.entry.mode
      (s.entry.ready.scalars.body s.entry.mode) s.entry.compatible.count copied.entered.readers
      (original.source.relayout copied.agrees)
  have binders : block.LocalBinders p.layout :=
    ⟨copied.binder, original.traits.2.1.relayout copied.agrees, trivial⟩
  have permission : (site.enter r).allowProcedureCalls = before.allowProcedureCalls :=
    (copied.checked.entered s.entry.compatible.count).2.1
  have disabled : (before.allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) →
      block.NoProcedures := by
    intro absent
    refine ⟨original.traits.2.2.1 ?_, trivial⟩
    change (site.enter r).allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])
    rwa [permission]
  have endMasks : masks after = masks inside := by
    change Masks.mk after.reads after.writes after.directCallees = Masks.mk inside.reads inside.writes inside.directCallees
    rw [show after.reads = inside.reads from source.exit_fields.2.1,
      show after.writes = inside.writes from source.exit_fields.2.2.1,
      show after.directCallees = inside.directCallees from source.exit_callees]
  refine ⟨block, SourceTree.CheckedTrace.iteration s.workers node insideTrace, composed,
    ⟨⟨⟨site.row r.bounds, rfl⟩, original.traits.1, trivial⟩, binders, disabled, original.traits.2.2.2, trivial⟩, ?_, ?_⟩
  · rw [endMasks]
    exact .iteration copied.checked copied.selected rfl copied.fresh original.masks .empty
  · have copiedFlag := congrArg ApplicationScan.acquiresProtected copied.checked.input
    have entered : (site.enter r).acquiresProtected = before.acquiresProtected := copiedFlag
    have returned : after.acquiresProtected = inside.acquiresProtected := by rw [← followed]; rfl
    have sites := original.sites
    rw [entered] at sites
    rw [returned]
    exact sites.iteration

noncomputable def Invocation.fullSourceSite {file} (p : OriginalBody file) (site : Invocation) : SourceSite :=
  match site.routine with
  | .statement => .statement site.scope site.before
  | .tail stop required => .range site.scope site.before (fullBody p site.scope site.before stop required).scan.position

private theorem full_scan_source_step {file} (lib : PhysicalLibrary) (p : OriginalBody file)
    (site : Invocation) (valid : file.Valid)
    (prior : ∀ (machine : OriginalBody file) (child : Invocation), child.weight file < site.weight file →
      Ordinary.PhysicalLengths machine → child.scope.catalog.library.completed ≤ child.scope.catalog.library.routines.length →
      SameDeclarations (CatalogDeclarations.lookup child.scope.catalog child.scope.ctx.arrayTypes)
        (machine.sources.bodies child.scope.catalog) →
      PhysicalEntry lib.toPhysicalWorkers machine child.scope child.before →
      (fullScan machine child).scan.position ≠ 0 →
      ∃ code, FullCheckedTrace lib.toPhysicalWorkers machine (child.fullSourceSite machine) code ∧
        FullSourceBlock machine child.scope child.before.allowProcedureCalls child.before (fullScan machine child) code)
    (lengths : Ordinary.PhysicalLengths p)
    (completed : site.scope.catalog.library.completed ≤ site.scope.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup site.scope.catalog site.scope.ctx.arrayTypes)
      (p.sources.bodies site.scope.catalog))
    (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before)
    (accepted : (fullScan p site).scan.position ≠ 0) :
    ∃ code, FullCheckedTrace lib.toPhysicalWorkers p (site.fullSourceSite p) code ∧
      FullSourceBlock p site.scope site.before.allowProcedureCalls site.before (fullScan p site) code := by
  obtain ⟨routine, scope, before⟩ := site
  cases routine with
  | tail stop required =>
    apply full_source_tail lib p lengths s _ accepted
    intro current advanced entered
    dsimp only
    intro positive
    exact prior p ⟨.statement, scope, current⟩ (tail_statement_rank advanced entered.entry.bounded)
      lengths completed declarations entered positive
  | statement =>
    have step := full_statement_equation lib p lengths s
    rw [step] at accepted ⊢
    let child := tailOf (fullScan p)
    cases choice : select scope before with
    | invalid => exact False.elim (accepted (by rw [fullStatement, choice]; rfl))
    | basic =>
      rw [fullStatement, choice] at accepted ⊢
      obtain ⟨code, decoded, composed, traits, masks, sites⟩ := full_basic_composition s.entry valid completed declarations accepted
      refine ⟨code, SourceTree.CheckedTrace.leaf s.workers ?_, composed, traits, masks, sites⟩
      change fullSourceStatement p scope before = _
      rw [fullSourceStatement, choice, decoded]
      rfl
    | conditional =>
      rw [fullStatement, choice] at accepted ⊢
      have opened : Keyword.conditional.after scope before ≠ 0 := selected_conditional_open choice
      apply full_source_if lib lengths s _ choice opened accepted
      intro current stop advanced entered
      dsimp only
      intro positive
      exact prior p ⟨.tail stop true, scope, current⟩ (Invocation.progress advanced entered.entry.bounded)
        lengths completed declarations entered positive
    | loop =>
      rw [fullStatement, choice] at accepted ⊢
      apply full_source_loop lib lengths s choice _ accepted
      intro r frame current stop advanced entered
      dsimp only
      intro positive
      exact prior (p.withLayout frame) ⟨.tail stop true, p.innerScope scope before r, current⟩
        (Invocation.progress advanced entered.entry.bounded) lengths completed declarations entered positive

private theorem full_scan_source {file} (lib : PhysicalLibrary) (p : OriginalBody file) (site : Invocation)
    (valid : file.Valid) (lengths : Ordinary.PhysicalLengths p)
    (completed : site.scope.catalog.library.completed ≤ site.scope.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup site.scope.catalog site.scope.ctx.arrayTypes)
      (p.sources.bodies site.scope.catalog))
    (s : PhysicalEntry lib.toPhysicalWorkers p site.scope site.before)
    (accepted : (fullScan p site).scan.position ≠ 0) :
    ∃ code, FullCheckedTrace lib.toPhysicalWorkers p (site.fullSourceSite p) code ∧
      FullSourceBlock p site.scope site.before.allowProcedureCalls site.before (fullScan p site) code :=
  full_scan_source_step lib p site valid
    (fun machine child _smaller sizes complete declared ready positive =>
      full_scan_source lib machine child valid sizes complete declared ready positive)
    lengths completed declarations s accepted
termination_by site.weight file

/-- An accepted complete application body yields one source-selected block
whose checks all discharge and whose full control composition executes on
every fitting runtime. Its mask trace preserves the native traversal;
coverage consumers and physical installation remain separate obligations. -/
theorem full_body_source {file} (lib : PhysicalLibrary) (p : OriginalBody file) {scope before stop required}
    (valid : file.Valid) (lengths : Ordinary.PhysicalLengths p)
    (completed : scope.catalog.library.completed ≤ scope.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes)
      (p.sources.bodies scope.catalog))
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (accepted : (fullBody p scope before stop required).scan.position ≠ 0) :
    let after := fullBody p scope before stop required
    ∃ code, FullSourceTrace p scope before after code ∧
      FullSourceBlock p scope before.allowProcedureCalls before after code := by
  obtain ⟨code, checked, source⟩ :=
    full_scan_source lib p ⟨.tail stop required, scope, before⟩ valid lengths completed declarations s accepted
  exact ⟨code, checked.source, source⟩

/-- The native worker certificate and semantic/mask composition are built
together for the identical deterministic source block. -/
theorem full_body_source_workers {file} (lib : PhysicalLibrary) (p : OriginalBody file) {scope before stop required}
    (valid : file.Valid) (lengths : Ordinary.PhysicalLengths p)
    (completed : scope.catalog.library.completed ≤ scope.catalog.library.routines.length)
    (declarations : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes)
      (p.sources.bodies scope.catalog))
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (accepted : (fullBody p scope before stop required).scan.position ≠ 0) :
    let after := fullBody p scope before stop required
    ∃ code, FullCheckedSourceTrace lib.toPhysicalWorkers p scope before after code ∧
      FullSourceBlock p scope before.allowProcedureCalls before after code :=
  full_scan_source lib p ⟨.tail stop required, scope, before⟩ valid lengths completed declarations s accepted

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
