module

public import Silver.ScalarControlApplicationFullSourceReading
public import Silver.ScalarControlApplicationFullTailEquation
public import Silver.ScalarControlApplicationFullWorkerTrace

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackages ApplicationPackageBodies ControlBlocks
open Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

def FullSourceStatementFrom {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope)
    (first : Nat) : Prop :=
  ∀ current, first ≤ current.scan.position → PhysicalEntry w p scope current →
    let out := fullScan p ⟨.statement, scope, current⟩
    out.scan.position ≠ 0 → ∃ code, FullCheckedTrace w p (.statement scope current) code ∧
      FullSourceBlock p scope current.allowProcedureCalls current out code

private theorem full_range_of_steps {file} {p : OriginalBody file} {scope stop required state items out}
    (steps : ApplicationTail.Reading (ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures)
      (reader (stepOf (fullScan p))) stop required state items out)
    (lib : PhysicalLibrary) (lengths : Ordinary.PhysicalLengths p) {first}
    (heads : FullSourceStatementFrom lib.toPhysicalWorkers p scope first) :
    first ≤ state.value.scan.position → PhysicalEntry lib.toPhysicalWorkers p scope state.value →
    ∃ code, FullCheckedSourceTrace lib.toPhysicalWorkers p scope state.value out code ∧
      FullSourceBlock p scope state.value.allowProcedureCalls state.value out code ∧
      state.value.scan.position ≤ out.scan.position := by
  induction steps with
  | done state _ _ _ =>
    intro _ s
    exact ⟨.empty, FullCheckedSourceTrace.empty _ _ _ _ s.workers, FullSourceBlock.empty .., Nat.le_refl _⟩
  | cons state next _ _ scanned advance _ ih =>
    intro earlier s
    have called : fullScan p ⟨.statement, scope, state.value⟩ = next := by
      change fullScan p ⟨.statement, ⟨file.prefixBytes, scope.ctx, scope.catalog, scope.procedures⟩, state.value⟩ = next at scanned
      rwa [← s.entry.text] at scanned
    have positive : (fullScan p ⟨.statement, scope, state.value⟩).scan.position ≠ 0 :=
      called ▸ Nat.ne_of_gt (Nat.zero_lt_of_lt advance)
    obtain ⟨one, tree, source⟩ := heads state.value earlier s positive
    have result := (fullScan_result lib p ⟨.statement, scope, state.value⟩ lengths p.layout s positive).1
    rw [called] at source result
    have nextStart := Nat.le_of_lt advance
    obtain ⟨rest, later, follows, upper⟩ := ih (Nat.le_trans earlier nextStart) result.ready
    rw [result.flag] at follows
    exact ⟨_, FullCheckedSourceTrace.prepend s.workers tree called advance upper later, source.append follows,
      Nat.le_trans nextStart upper⟩

theorem full_source_tail {file} (lib : PhysicalLibrary) (p : OriginalBody file) {scope before stop required}
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p scope before)
    (heads : FullSourceStatementFrom lib.toPhysicalWorkers p scope before.scan.position)
    (accepted : (fullBody p scope before stop required).scan.position ≠ 0) :
    let after := fullBody p scope before stop required
    ∃ code, FullCheckedSourceTrace lib.toPhysicalWorkers p scope before after code ∧
      FullSourceBlock p scope before.allowProcedureCalls before after code := by
  let step := stepOf (fullScan p)
  let frame := ApplicationTail.fileFrame file scope.ctx scope.catalog scope.procedures
  have same : tailFrame scope = frame := by simp only [tailFrame, frame, ApplicationTail.fileFrame, s.entry.text]
  have native := full_body_equation lib p lengths s (stop := stop) (required := required)
  have positive := native ▸ accepted
  have ran : frame.run (reader step) before stop required = fullBody p scope before stop required :=
    (same ▸ (tail_success positive).symm).trans native.symm
  obtain ⟨⟨items, steps, _⟩, _, _, _⟩ := frame.original (reader step) before stop required ran accepted
  obtain ⟨code, trace, source, _⟩ := full_range_of_steps steps lib lengths heads (Nat.le_refl _) s
  exact ⟨code, trace, source⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
