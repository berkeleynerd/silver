module

public import Silver.ScalarControlOrdinarySourceSequence

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate Packages BodyNative ApplicationPackages ControlBlocks

private theorem source_conditional {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : SourceCalls p run) (place : p.Local scope) (entry : p.Entry scope before)
    (node : sourceStep p ⟨.conditional, scope, before⟩ = stepWith p run .conditional scope before)
    (selected : Routine.Selected .conditional scope before)
    (accepted : (execute (p.recursive run) {scope, before} conditionalFunction).scan.position ≠ 0) :
    SourceResult p ⟨.conditional, scope, before⟩ (execute (p.recursive run) {scope, before} conditionalFunction) := by
  rw [conditional_eq] at accepted ⊢
  obtain ⟨openAt, yes, no, _, joined⟩ := conditional_accepted accepted
  obtain ⟨guard, x, y, tree, left, right, block⟩ := source_arm sound prior place entry "if" (by decide) selected openAt yes no
  exact ⟨.conditional guard x y .empty, SourceTree.Trace.conditional
    (node.trans ((ite_eq_right accepted).trans tree)) left right, block _ (joined ▸ rfl)⟩

private theorem source_alternative {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : SourceCalls p run) (place : p.Local scope) (entry : p.Entry scope before)
    (node : sourceStep p ⟨.alternative, scope, before⟩ = stepWith p run .alternative scope before)
    (accepted : (execute (p.recursive run) {scope, before} alternativeFunction).scan.position ≠ 0) :
    SourceResult p ⟨.alternative, scope, before⟩ (execute (p.recursive run) {scope, before} alternativeFunction) := by
  rw [alternative_eq] at accepted ⊢
  unfold alternative at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases found : fixedAfter scope.text before.scan.position "elsif" true ≠ 0
  · rw [ite_eq_left found] at accepted ⊢
    let a := arm (p.recursive run) scope before "elsif"
    by_cases stalled : a.positive.scan.position ≤ before.scan.position
    · rw [ite_eq_left stalled] at accepted; exact False.elim (accepted rfl)
    rw [ite_eq_right stalled] at accepted ⊢
    by_cases still : a.yes.scan.position ≤ before.scan.position
    · rw [ite_eq_left still] at accepted; exact False.elim (accepted rfl)
    rw [ite_eq_right still] at accepted ⊢
    obtain ⟨guard, x, y, tree, left, right, block⟩ := source_arm sound prior place entry "elsif" (by decide) found
      (Nat.lt_of_not_ge stalled) (Nat.lt_of_not_ge still) accepted
    refine ⟨.conditional guard x y .empty, SourceTree.Trace.conditional ?_ left right, before, rfl, block _ rfl⟩
    rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_left found, tree]
  rw [ite_eq_right found] at accepted ⊢
  by_cases otherwise : fixedAfter scope.text before.scan.position "else" true ≠ 0
  · rw [ite_eq_left otherwise] at accepted ⊢
    let start := token scope.text before (.word "else")
    by_cases stalled : start.scan.position ≤ before.scan.position
    · rw [ite_eq_left stalled] at accepted; exact False.elim (accepted rfl)
    rw [ite_eq_right stalled] at accepted ⊢
    have entered : p.Entry scope start := entry.token place.role (by decide : "else".toList ≠ []) otherwise
    obtain ⟨code, child, original⟩ := prior (.read .endOnly) scope start place entered trivial accepted
    refine ⟨code, SourceTree.Trace.follow ?_ child, start, rfl, original⟩
    rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right found, ite_eq_left otherwise]; rfl
  rw [ite_eq_right otherwise] at accepted ⊢
  by_cases ending : fixedAfter scope.text before.scan.position "end" true ≠ 0
  · rw [ite_eq_left ending]
    refine ⟨.empty, SourceTree.Trace.leaf ?_, before, rfl, SourceBlock.empty ..⟩
    rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right found, ite_eq_right otherwise, ite_eq_left ending]
  · rw [ite_eq_right ending] at accepted; exact False.elim (accepted rfl)

private theorem source_loop {file p run scope before} (prior : SourceCalls (file := file) p run)
    (place : p.Local scope) (entry : p.Entry scope before)
    (node : sourceStep p ⟨.loopBody, scope, before⟩ = stepWith p run .loopBody scope before)
    (accepted : (Loop.statement .ordinary (p.loopSite scope before) (loopChildren run scope)).scan.position ≠ 0) :
    SourceResult p ⟨.loopBody, scope, before⟩ (Loop.statement .ordinary (p.loopSite scope before) (loopChildren run scope)) := by
  let site := p.loopSite scope before
  let calls := loopChildren run scope
  let out := Loop.statement .ordinary site calls
  obtain ⟨r, src⟩ := Loop.source accepted
  let inner := p.innerScope scope before r
  let inside := calls.run site r
  obtain ⟨h, chosen, checked, allowed, _, space, frame⟩ :=
    entry.loopEntryFrame src.opened (place.flow _) (place.lengths _)
  have entered : p.Entry inner (site.enter r) := frame p.layout
    (entry.loopCaller place.role place.states (site.binder_after allowed entry.bounded))
  obtain ⟨code, body, original⟩ := prior (.read .endOnly) inner (site.enter r) (place.inner before r) entered trivial src.exit_fields.2.2.2.2
  have child : SourceBlock p inner (site.enter r).allowProcedureCalls (site.enter r) inside code := original
  let block := Block.iteration (site.inner r) (scope.ctx.scalarNames.length + 1) h code .empty
  have advances : before.scan.position < inside.scan.position := of_decide_eq_true src.child
  have finish : before.scan.position < (Loop.ending site r inside).scan.position := src.ended ▸ src.advanced
  have safe : ¬ (inside.scan.position ≤ before.scan.position ∨ (Loop.ending site r inside).scan.position ≤ before.scan.position) :=
    fun v => v.elim (Nat.not_le_of_gt advances) (Nat.not_le_of_gt finish)
  have linked : sourceStep p ⟨.loopBody, scope, before⟩ =
      some (.iteration (site.inner r) (scope.ctx.scalarNames.length + 1) h ⟨.read .endOnly, inner, site.enter r⟩) := by
    rw [node]; simp only [stepWith, src.opened, bind, Option.bind_some, chosen.header_read]
    exact ite_eq_right safe
  have composed := src.composed checked entry.ready.scalars.count space entry.mode (entry.ready.scalars.body entry.mode)
    entry.compatible.count entered.readers child.source
  have layout := local_layout entry.caller place.role
  have binders : block.LocalBinders p.layout := layout ▸ block.localBinders
  have permission : (site.enter r).allowProcedureCalls = before.allowProcedureCalls := (checked.entered entry.compatible.count).2.1
  have disabled : (before.allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) →
      block.NoProcedures := by
    intro absent
    refine ⟨child.traits.2.2.1 ?_, trivial⟩
    change (site.enter r).allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])
    rwa [permission]
  exact ⟨block, SourceTree.Trace.iteration linked body, composed,
    ⟨⟨⟨site.row r.bounds, rfl⟩, child.traits.1, trivial⟩, binders, disabled, child.traits.2.2.2, trivial⟩⟩

private theorem source_transition {file} (p : OriginalBody file) (site : Invocation) (run : BodyReader)
    (sound : p.SoundCalls run) (prior : SourceCalls p run)
    (node : sourceStep p site = stepWith p run site.routine site.scope site.before)
    (place : p.Local site.scope) (entry : p.Entry site.scope site.before) (selected : site.routine.Selected site.scope site.before)
    (accepted : (p.transition run site.routine site.scope site.before).scan.position ≠ 0) :
    SourceResult p site (p.transition run site.routine site.scope site.before) := by
  obtain ⟨routine, scope, before⟩ := site
  cases routine with
  | statement => exact source_statement prior place entry node accepted
  | conditional => exact source_conditional sound prior place entry node selected accepted
  | alternative => exact source_alternative sound prior place entry node accepted
  | loopBody => exact source_loop prior place entry node accepted
  | read stop => exact source_read sound prior place entry stop node accepted
  | tailModel stop => exact source_tailModel sound prior place entry stop node accepted
  | tail stop =>
    obtain ⟨code, child, block⟩ := prior (.tailModel stop) scope before place entry trivial accepted
    exact ⟨code, SourceTree.Trace.follow node child, block⟩

private theorem native_source {file} (p : OriginalBody file) (site : Invocation)
    (place : p.Local site.scope) (entry : p.Entry site.scope site.before) (selected : site.routine.Selected site.scope site.before)
    (accepted : (p.nativeRead site).scan.position ≠ 0) : SourceResult p site (p.nativeRead site) := by
  rw [p.nativeRead_eq] at accepted ⊢
  let run := below file site p.nativeRead
  have sound : p.SoundCalls run := by
    intro routine scope before frame legal pick success
    by_cases smaller : (Invocation.mk routine scope before).weight file < site.weight file
    · have same : run routine scope before = p.nativeRead ⟨routine, scope, before⟩ := ite_eq_left smaller
      rw [same] at success ⊢; exact p.native_result _ frame legal pick success
    · have failed : run routine scope before = Basic.invalid before := ite_eq_right smaller
      rw [failed] at success; exact False.elim (success rfl)
  apply source_transition p site run sound _ rfl place entry selected accepted
  intro routine scope before frame legal pick success
  let child : Invocation := ⟨routine, scope, before⟩
  by_cases smaller : child.weight file < site.weight file
  · have same : run routine scope before = p.nativeRead child := ite_eq_left smaller
    rw [same] at success ⊢
    exact native_source p child frame legal pick success
  · have failed : run routine scope before = Basic.invalid before := ite_eq_right smaller
    rw [failed] at success; exact False.elim (success rfl)
termination_by site.weight file

/-- For either required-body mode and every stop, the ranked original
ordinary reader returns a unique source block with its checked composition. -/
theorem body_source {file} (p : OriginalBody file) {scope before stop required}
    (place : p.Local scope) (entry : p.Entry scope before)
    (accepted : (p.ordinary_scan scope before stop required).scan.position ≠ 0) :
    let after := p.ordinary_scan scope before stop required
    ∃ code, SourceTrace p scope before stop required code ∧ SourceBlock p scope before.allowProcedureCalls before after code := by
  cases required with
  | false => exact native_source p ⟨.tail stop, scope, before⟩ place entry trivial accepted
  | true => exact native_source p ⟨.read stop, scope, before⟩ place entry trivial accepted

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
