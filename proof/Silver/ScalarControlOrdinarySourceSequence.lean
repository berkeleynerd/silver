module

public import Silver.ScalarControlOrdinarySourceGuard

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Compose Predicate Packages BodyNative ApplicationPackages ControlBlocks

theorem source_statement {file p run scope before} (prior : SourceCalls (file := file) p run)
    (place : p.Local scope) (entry : p.Entry scope before)
    (node : sourceStep p ⟨.statement, scope, before⟩ = stepWith p run .statement scope before)
    (accepted : (model (p.recursive run) {scope, before} dispatch).scan.position ≠ 0) :
    SourceResult p ⟨.statement, scope, before⟩ (model (p.recursive run) {scope, before} dispatch) := by
  rw [dispatch_eq] at accepted ⊢
  dsimp only [OriginalBody.recursive] at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases cond : fixedAfter scope.text before.scan.position "if" true ≠ 0
  · rw [ite_eq_left cond] at accepted ⊢
    obtain ⟨code, traced, source⟩ := prior .conditional scope before place entry cond accepted
    exact ⟨code, SourceTree.Trace.follow (by rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_left cond]) traced, source⟩
  rw [ite_eq_right cond] at accepted ⊢
  by_cases loop : fixedAfter scope.text before.scan.position "for" true ≠ 0
  · rw [ite_eq_left loop] at accepted ⊢
    obtain ⟨code, traced, source⟩ := prior .loopBody scope before place entry loop accepted
    exact ⟨code, SourceTree.Trace.follow (by rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right cond, ite_eq_left loop]) traced, source⟩
  rw [ite_eq_right loop] at accepted ⊢
  obtain ⟨code, found, read⟩ := Application.source_leaf entry accepted
  refine ⟨code, SourceTree.Trace.leaf ?_, read.source, read.traits⟩
  rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right cond, ite_eq_right loop, found, Option.map_some]

private theorem sequence_children {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : SourceCalls p run) (place : p.Local scope) (entry : p.Entry scope before)
    {routine tail : Routine} (isTail : tail ≠ .alternative)
    (selected : tail.Selected scope (run .statement scope before))
    (positive : (run .statement scope before).scan.position ≠ 0)
    (accepted : (run tail scope (run .statement scope before)).scan.position ≠ 0)
    (node : sourceStep p ⟨routine, scope, before⟩ = some (.sequence ⟨.statement, scope, before⟩
      ⟨tail, scope, run .statement scope before⟩)) :
    ∃ code, SourceTree.Trace (sourceStep p) ⟨routine, scope, before⟩ code ∧
      SourceBlock p scope before.allowProcedureCalls before (run tail scope (run .statement scope before)) code := by
  let next := run .statement scope before
  have step := sound .statement scope before place entry trivial positive
  obtain ⟨x, head, left⟩ := prior .statement scope before place entry trivial positive
  obtain ⟨y, more, right⟩ := prior tail scope next place (step.returned.entry place entry) selected accepted
  have last : SourceBlock p scope next.allowProcedureCalls next (run tail scope next) y := by
    cases tail <;> first | exact right | contradiction
  rw [step.returned.flag] at last
  exact ⟨x.append y, SourceTree.Trace.sequence node head more, SourceBlock.append left last⟩

theorem source_read {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : SourceCalls p run) (place : p.Local scope) (entry : p.Entry scope before) (stop : BodyStop)
    (node : sourceStep p ⟨.read stop, scope, before⟩ = stepWith p run (.read stop) scope before)
    (accepted : (execute (p.recursive run) {scope, before, stop} readFunction).scan.position ≠ 0) :
    SourceResult p ⟨.read stop, scope, before⟩ (execute (p.recursive run) {scope, before, stop} readFunction) := by
  rw [read_eq] at accepted ⊢
  dsimp only [OriginalBody.recursive] at accepted ⊢
  let next := run .statement scope before
  by_cases failed : next.scan.position = 0
  · rw [ite_eq_left failed] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right failed] at accepted ⊢
  apply sequence_children sound prior place entry (tail := .tail stop) (by intro h; cases h) trivial failed accepted
  rw [node]; exact ite_eq_right failed

theorem source_tailModel {file p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : SourceCalls p run) (place : p.Local scope) (entry : p.Entry scope before) (stop : BodyStop)
    (node : sourceStep p ⟨.tailModel stop, scope, before⟩ = stepWith p run (.tailModel stop) scope before)
    (accepted : (model (p.recursive run) {scope, before, stop} tailModelBody).scan.position ≠ 0) :
    SourceResult p ⟨.tailModel stop, scope, before⟩ (model (p.recursive run) {scope, before, stop} tailModelBody) := by
  rw [tail_eq] at accepted ⊢
  dsimp only [OriginalBody.recursive] at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases stopped : atBodyStop scope.text before.scan.position stop = true
  · rw [ite_eq_left stopped]
    exact ⟨.empty, SourceTree.Trace.leaf (by rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_left stopped]), SourceBlock.empty ..⟩
  rw [ite_eq_right stopped] at accepted ⊢
  let next := run .statement scope before
  by_cases stalled : next.scan.position ≤ before.scan.position
  · rw [ite_eq_left stalled] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right stalled] at accepted ⊢
  apply sequence_children sound prior place entry (tail := .tailModel stop) (by intro h; cases h) trivial
    (Nat.ne_of_gt (Nat.zero_lt_of_lt (Nat.lt_of_not_ge stalled))) accepted
  rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right stopped]
  exact ite_eq_right stalled

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
