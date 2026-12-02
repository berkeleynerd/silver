module

public import Silver.ScalarControlOrdinaryPhysicalEntry

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate Compose BodyNative ApplicationPackages ControlBlocks ConditionNative.Reached

theorem worker_statement {file w p run scope before} (prior : WorkerCalls (file := file) w p run)
    (input : PhysicalEntry w p scope before)
    (node : sourceStep p ⟨.statement, scope, before⟩ = stepWith p run .statement scope before)
    (accepted : (model (p.recursive run) {scope, before} dispatch).scan.position ≠ 0) :
    ReturnedWorkers w p ⟨.statement, scope, before⟩ (model (p.recursive run) {scope, before} dispatch) := by
  rw [dispatch_eq] at accepted ⊢
  dsimp only [OriginalBody.recursive] at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases cond : fixedAfter scope.text before.scan.position "if" true ≠ 0
  · rw [ite_eq_left cond] at accepted ⊢
    obtain ⟨flow, child⟩ := prior .conditional scope before input cond accepted
    have picked : sourceStep p ⟨.statement, scope, before⟩ = some (.follow ⟨.conditional, scope, before⟩) := by
      rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_left cond]
    exact ⟨flow, SourceTree.check_node input.workers picked child⟩
  rw [ite_eq_right cond] at accepted ⊢
  by_cases loop : fixedAfter scope.text before.scan.position "for" true ≠ 0
  · rw [ite_eq_left loop] at accepted ⊢
    obtain ⟨flow, child⟩ := prior .loopBody scope before input loop accepted
    have picked : sourceStep p ⟨.statement, scope, before⟩ = some (.follow ⟨.loopBody, scope, before⟩) := by
      rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right cond, ite_eq_left loop]
    exact ⟨flow, SourceTree.check_node input.workers picked child⟩
  rw [ite_eq_right loop] at accepted ⊢
  obtain ⟨code, found, _⟩ := Application.source_leaf input.entry accepted
  have pick : sourceStep p ⟨.statement, scope, before⟩ = some (.leaf code) := by
    rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right cond, ite_eq_right loop, found, Option.map_some]
  exact ⟨basicNativeFlow input.entry input.context input.flow accepted, SourceTree.check_node input.workers pick trivial⟩

private theorem sequence_workers {file w p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : WorkerCalls w p run) (input : PhysicalEntry w p scope before) {routine tail : Routine}
    (selected : tail.Selected scope (run .statement scope before))
    (positive : (run .statement scope before).scan.position ≠ 0)
    (accepted : (run tail scope (run .statement scope before)).scan.position ≠ 0)
    (node : sourceStep p ⟨routine, scope, before⟩ = some (.sequence ⟨.statement, scope, before⟩
      ⟨tail, scope, run .statement scope before⟩)) :
    ReturnedWorkers w p ⟨routine, scope, before⟩ (run tail scope (run .statement scope before)) := by
  obtain ⟨headFlow, cooked⟩ := prior .statement scope before input trivial positive
  have result := sound .statement scope before input.place input.entry trivial positive
  have next : PhysicalEntry w p scope (run .statement scope before) :=
    {input with entry := result.returned.entry input.place input.entry, flow := headFlow}
  obtain ⟨last, rest⟩ := prior tail scope _ next selected accepted
  exact ⟨last, SourceTree.check_node input.workers node ⟨cooked, rest⟩⟩

theorem worker_read {file w p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : WorkerCalls w p run) (input : PhysicalEntry w p scope before) (stop : BodyStop)
    (node : sourceStep p ⟨.read stop, scope, before⟩ = stepWith p run (.read stop) scope before)
    (accepted : (execute (p.recursive run) {scope, before, stop} readFunction).scan.position ≠ 0) :
    ReturnedWorkers w p ⟨.read stop, scope, before⟩ (execute (p.recursive run) {scope, before, stop} readFunction) := by
  rw [read_eq] at accepted ⊢
  dsimp only [OriginalBody.recursive] at accepted ⊢
  let next := run .statement scope before
  by_cases failed : next.scan.position = 0
  · rw [ite_eq_left failed] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right failed] at accepted ⊢
  exact sequence_workers sound prior input (tail := .tail stop) trivial failed accepted (node.trans (ite_eq_right failed))

theorem worker_tail {file w p run scope before} (sound : OriginalBody.SoundCalls (file := file) p run)
    (prior : WorkerCalls w p run) (input : PhysicalEntry w p scope before) (stop : BodyStop)
    (node : sourceStep p ⟨.tailModel stop, scope, before⟩ = stepWith p run (.tailModel stop) scope before)
    (accepted : (model (p.recursive run) {scope, before, stop} tailModelBody).scan.position ≠ 0) :
    ReturnedWorkers w p ⟨.tailModel stop, scope, before⟩ (model (p.recursive run) {scope, before, stop} tailModelBody) := by
  rw [tail_eq] at accepted ⊢
  dsimp only [OriginalBody.recursive] at accepted ⊢
  by_cases missing : before.scan.position = 0
  · rw [ite_eq_left missing] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at accepted ⊢
  by_cases stopped : atBodyStop scope.text before.scan.position stop = true
  · rw [ite_eq_left stopped]
    have picked : sourceStep p ⟨.tailModel stop, scope, before⟩ = some (.leaf .empty) := by
      rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_left stopped]
    exact ⟨input.flow, SourceTree.check_node input.workers picked trivial⟩
  rw [ite_eq_right stopped] at accepted ⊢
  let next := run .statement scope before
  by_cases stalled : next.scan.position ≤ before.scan.position
  · rw [ite_eq_left stalled] at accepted; exact False.elim (accepted rfl)
  rw [ite_eq_right stalled] at accepted ⊢
  apply sequence_workers sound prior input (tail := .tailModel stop) trivial
    (Nat.ne_of_gt (Nat.zero_lt_of_lt (Nat.lt_of_not_ge stalled))) accepted
  rw [node]; simp only [stepWith, ite_eq_right missing, ite_eq_right stopped]
  exact ite_eq_right stalled

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
