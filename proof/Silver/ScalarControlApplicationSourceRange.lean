module

public import Silver.ScalarControlApplicationSourceReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageBodies ControlBlocks
open Ordinary (OriginalBody Scope)

theorem scan_layout {file} (p : OriginalBody file) (frame : FrameLayout) (site : Invocation) :
    scan (p.withLayout frame) site = scan p site := by
  rw [scan_eq (p.withLayout frame), scan_eq p]
  have children : below file site (scan (p.withLayout frame)) = below file site (scan p) := by
    funext child
    by_cases smaller : child.weight file < site.weight file
    · simp only [below, ite_eq_left smaller]; exact scan_layout p frame child
    · simp only [below, ite_eq_right smaller]
  rw [children]
  cases site with
  | mk routine scope before => cases routine <;> rfl
termination_by site.weight file

theorem sourceStep_layout {file} (p : OriginalBody file) (frame : FrameLayout) :
    sourceStep (p.withLayout frame) = sourceStep p := by
  have scans : scan (p.withLayout frame) = scan p := funext (scan_layout p frame)
  funext site
  cases site <;> simp only [sourceStep, sourceRange, sourceArms, sourceStatement, sourceAlternative, sourceChild, body, scans] <;> rfl

/-- The following callback is used only at the native statements actually
reached by this positive tail. The parent cursor bounds their source rank. -/
def SourceStatementFrom {file} (p : OriginalBody file) (scope : Scope) (first : Nat) : Prop :=
  ∀ current, first ≤ current.scan.position → p.Entry scope current → PriorStates scope current →
    let out := scan p ⟨.statement, scope, current⟩
    out.scan.position ≠ 0 → ∃ code, SourceTree.Trace (sourceStep p) (.statement scope current) code ∧
      SourceBlock p scope current.allowProcedureCalls current out code

private theorem range_of_steps {file} {p : OriginalBody file} {scope stop required state items out}
    (steps : ApplicationTail.Reading (ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures)
      (reader (stepOf (scan p))) stop required state items out)
    (family : Family p scope) {first} (heads : SourceStatementFrom p scope first) :
    first ≤ state.value.scan.position → p.Entry scope state.value → PriorStates scope state.value →
    ∃ code, SourceTrace p scope state.value out code ∧
      SourceBlock p scope state.value.allowProcedureCalls state.value out code ∧ state.value.scan.position ≤ out.scan.position := by
  induction steps with
  | done state _ _ _ =>
    intro _ _ _
    exact ⟨.empty, SourceTrace.empty .., SourceBlock.empty .., Nat.le_refl _⟩
  | cons state next _ _ scanned advance _ ih =>
    intro earlier entry states
    have called : scan p ⟨.statement, scope, state.value⟩ = next := by
      change scan p ⟨.statement, ⟨file.prefixBytes, scope.ctx, scope.catalog, scope.procedures⟩, state.value⟩ = next at scanned
      rwa [← entry.text] at scanned
    have positive : (scan p ⟨.statement, scope, state.value⟩).scan.position ≠ 0 :=
      called ▸ Nat.ne_of_gt (Nat.zero_lt_of_lt advance)
    obtain ⟨one, tree, source⟩ := heads state.value earlier entry states positive
    have result := (scan_result p ⟨.statement, scope, state.value⟩ p.layout family entry states positive).1
    rw [called] at source result
    have nextStart := Nat.le_of_lt advance
    obtain ⟨rest, later, follows, upper⟩ := ih (Nat.le_trans earlier nextStart) result.entry (states.forward nextStart)
    rw [result.flag] at follows
    exact ⟨_, SourceTrace.prepend tree called advance upper later, source.append follows, Nat.le_trans nextStart upper⟩

theorem source_tail {file} (p : OriginalBody file) {scope before stop required}
    (family : Family p scope) (entry : p.Entry scope before) (states : PriorStates scope before)
    (heads : SourceStatementFrom p scope before.scan.position)
    (accepted : (body p scope before stop required).scan.position ≠ 0) :
    let after := body p scope before stop required
    ∃ code, SourceTrace p scope before after code ∧ SourceBlock p scope before.allowProcedureCalls before after code := by
  let step := stepOf (scan p)
  let frame := ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures
  have same : tailFrame scope = frame := by simp only [tailFrame, frame, ApplicationTail.fileFrame, entry.text]
  have native := body_equation p family entry states (stop := stop) (required := required)
  have positive := native ▸ accepted
  have ran : frame.run (reader step) before stop required = body p scope before stop required :=
    (same ▸ (tail_success positive).symm).trans native.symm
  obtain ⟨⟨items, steps, _⟩, _, _, _⟩ := frame.original (reader step) before stop required ran accepted
  obtain ⟨code, trace, source, _⟩ := range_of_steps steps family heads (Nat.le_refl _) entry states
  exact ⟨code, trace, source⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
