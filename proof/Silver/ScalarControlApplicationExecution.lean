module

public import Silver.ScalarControlApplicationLoop

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ControlBlocks
open Ordinary (OriginalBody Scope)

def StatementSound {file} (p : OriginalBody file) (step : Reader) (scope : Scope) : Prop :=
  ∀ {before}, p.Entry scope before → PriorStates scope before → (step scope before).scan.position ≠ 0 →
    Success p scope before (step scope before) ∧ before.scan.position < (step scope before).scan.position

theorem tail_result {file p step scope before stop required} (statements : StatementSound (file := file) p step scope)
    (entry : p.Entry scope before) (prior : PriorStates scope before)
    (positive : (tail step scope before stop required).scan.position ≠ 0) :
    let out := tail step scope before stop required
    Success p scope before out ∧ atBodyStop file.prefixBytes out.scan.position stop = true ∧
      (required = true → before.scan.position < out.scan.position) := by
  let out := tail step scope before stop required
  let frame := ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures
  have same : tailFrame scope = frame := by simp only [tailFrame, frame, ApplicationTail.fileFrame, entry.text]
  have original : frame.run (reader step) before stop required = out := same ▸ (tail_success positive).symm
  let legal := fun scan : ApplicationScan =>
    p.Entry scope scan ∧ PriorStates scope scan ∧ scan.allowProcedureCalls = before.allowProcedureCalls ∧
      TracedReading p scope before.allowProcedureCalls before scan
  have leaf (input result : ApplicationScan) (valid : legal input) (_ : input.scan.position ≠ 0)
      (_ : atBodyStop file.prefixBytes input.scan.position stop = false)
      (scanned : frame.statement (reader step) input = result)
      (advanced : input.scan.position < result.scan.position) : legal result := by
    have called : step scope input = result := by
      change step ⟨file.prefixBytes, scope.ctx, scope.catalog, scope.procedures⟩ input = result at scanned
      rwa [← entry.text] at scanned
    clear scanned
    subst result
    obtain ⟨checked, _⟩ := statements valid.1 valid.2.1 (Nat.ne_of_gt (Nat.zero_lt_of_lt advanced))
    have piece := checked.trace
    rw [valid.2.2.1] at piece
    exact ⟨checked.entry, valid.2.1.forward checked.forward, checked.flag.trans valid.2.2.1,
      valid.2.2.2.append piece⟩
  obtain ⟨⟨_, steps, _⟩, stopped, forward, nonempty⟩ := frame.original (reader step) before stop required original positive
  have final := ApplicationTail.reading_preserves steps (valid := legal) ⟨entry, prior, rfl, TracedReading.empty ..⟩ leaf
  exact ⟨⟨final.2.2.2, final.1, final.2.2.1, forward⟩, stopped, nonempty⟩

def ChildTails {file} (p : OriginalBody file) (child : Tail) :=
  ∀ frame scope, Family (p.withLayout frame) scope → TailSound (p.withLayout frame) child scope

theorem statement_result {file p child scope} (family : Family (file := file) p scope)
    (recursion : ChildTails p child) : StatementSound p (statement p child) scope := by
  intro before entry states accepted
  unfold statement select at accepted ⊢
  by_cases empty : before.scan.position = 0
  · rw [ite_eq_left empty] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right empty] at accepted ⊢
  by_cases branch : Keyword.conditional.after scope before ≠ 0
  · rw [ite_eq_left branch] at accepted ⊢
    exact conditional_result family (recursion p.layout scope family) entry states branch accepted
  rw [ite_eq_right branch] at accepted ⊢
  by_cases loop : Keyword.loop.after scope before ≠ 0
  · rw [ite_eq_left loop] at accepted ⊢
    by_cases locked : scope.catalog.role = .protectedAction
    · rw [ite_eq_left locked] at accepted
      exact False.elim (accepted rfl)
    rw [ite_eq_right locked] at accepted ⊢
    exact loop_result family entry states
      (fun r frame => recursion frame (p.innerScope scope before r) (family.inner before r frame)) accepted
  · rw [ite_eq_right loop] at accepted ⊢
    obtain ⟨_, next, flag, forward⟩ := basic_result entry accepted
    exact ⟨⟨basic_traced entry accepted, next, flag, Nat.le_of_lt forward⟩, forward⟩

def ReachedStatements {file} (p : OriginalBody file) (step : Reader) :=
  ∀ frame scope, Family (p.withLayout frame) scope → StatementSound (p.withLayout frame) step scope

theorem reached_tails {file p step} (sound : ReachedStatements (file := file) p step) : ChildTails p (tail step) :=
  fun frame scope family {_ _ _} entry states accepted => (tail_result (sound frame scope family) entry states accepted).1

/-- Every successful finite unfolding is read from the original basic,
conditional, and loop scans, including the disabled permission of functions. -/
theorem execute_sound {file} (p : OriginalBody file) (depth : Nat) : ReachedStatements p (execute p depth) := by
  induction depth with
  | zero => exact fun _ _ _ {_} _ _ accepted => False.elim (accepted rfl)
  | succ _ prior =>
    intro frame scope family
    exact statement_result (p := p.withLayout frame) family (reached_tails prior)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
