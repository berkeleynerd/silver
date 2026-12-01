module

public import Silver.ScalarControlOriginalLeaves

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Predicate Compose ApplicationPackages ControlBlocks

/-- These are the active facts needed by the next expression reader. -/
structure ReaderDomain (ctx : ParseContext) (facts : ActiveFlow) : Prop where
  cells : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts
  path : facts.path.Bounded

theorem ReaderDomain.replace {ctx facts} (ready : ReaderDomain ctx facts) {slot : Nat}
    (mutable : (ScalarExpression.binding ctx.scalarNames slot).mutable = true) (bounds : Integer.Interval) :
    ReaderDomain ctx (facts.replace slot bounds) := by
  refine ⟨⟨(ActiveFlow.replace_count ..).trans ready.cells.count, ?_⟩,
    by simpa only [ActiveFlow.replace_path] using ready.path⟩
  intro i positive active immutable declared fixed
  have different : i ≠ slot := fun same => Bool.noConfusion ((same ▸ immutable).symm.trans mutable)
  by_cases zero : slot = 0
  · simpa only [ActiveFlow.replace, zero, ↓reduceIte] using ready.cells.immutable i positive active immutable declared fixed
  have other : i - 1 ≠ slot - 1 := by omega
  simpa only [ActiveFlow.replace, zero, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_ne other.symm] using
    ready.cells.immutable i positive active immutable declared fixed

theorem ReaderDomain.withPath {ctx facts} (ready : ReaderDomain ctx facts) {path : PathFacts.Context}
    (bounded : path.Bounded) : ReaderDomain ctx {facts with path} := ⟨⟨ready.cells.count, ready.cells.immutable⟩, bounded⟩

private theorem finished {ctx text before raw} (legal : ReaderDomain ctx raw.scan.facts)
    (progress : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position) :
    (Basic.finish text before raw).scan.position ≤ text.length + 1 ∧
      ReaderDomain ctx (Basic.finish text before raw).scan.facts := by
  rw [Basic.finish, ite_eq_right (Nat.not_le.mpr progress)]
  exact ⟨fixedAfter_result_bound _ _ ";" false (by decide), legal⟩

private theorem assignment {ctx before} (ready : ReaderDomain ctx before.facts) (rhs : Assignments.Rhs)
    {text : Source} (positive : (rhs.scan text ctx before).position ≠ 0) :
    ReaderDomain ctx (rhs.scan text ctx before).facts := by
  cases rhs with
  | integer value =>
    let slot := scalarTarget text ctx before.position
    change (Assignments.integerScan ctx before slot value.original.after value.bounds).position ≠ 0 at positive
    unfold Assignments.Rhs.scan Assignments.integerScan at *
    dsimp only at *
    split at positive
    · exact False.elim (positive rfl)
    · rename_i allowed
      have writable : (ScalarExpression.binding ctx.scalarNames slot).mutable = true := by
        apply Bool.eq_true_of_ne_false
        intro immutable
        exact allowed (.inr (.inl (by simp only [immutable, Bool.not_false])))
      rw [ite_eq_right allowed]
      exact ready.replace writable _
  | boolean value =>
    simp only [Assignments.Rhs.scan, Assignments.booleanScan] at positive ⊢
    split at positive
    · exact False.elim (positive rfl)
    · rename_i permitted
      rw [ite_eq_right permitted]
      exact ready

/-- The six successful StepAt arms supply the original closing cursor. A
scalar assignment can replace only its physically writable cell. The reject
arm changes the path and the other four arms keep both scalar fields. -/
theorem basic_domain {file ctx catalog static lengths before item after}
    (source : Statements.StepAt file ctx catalog static lengths before item after)
    (legal : ReaderDomain ctx before.scan.facts) :
    after.scan.position ≤ file.prefixBytes.length + 1 ∧ ReaderDomain ctx after.scan.facts := by
  cases source with
  | null =>
    exact ⟨fixedAfter_result_bound _ _ ";" false (by decide), legal⟩
  | reject read =>
    rw [read.result]
    exact finished (legal.withPath (PathFacts.Context.reject_bounded legal.path)) read.progress
  | @assignment rhs _ _ _ _ _ _ _ accepted advanced =>
    have scan : (rhs.finish file.prefixBytes ctx catalog before).scan = rhs.scan file.prefixBytes ctx before.scan := by
      unfold Assignments.Rhs.finish
      dsimp only
      split <;> rfl
    exact finished (scan ▸ assignment legal rhs accepted) (scan ▸ advanced)
  | arrayAssignment _ _ _ _ _ advanced => exact finished legal advanced
  | textAssignment original _ =>
    constructor
    · rw [original.fields.1]
      exact fixedAfter_result_bound _ _ ";" false (by decide)
    · rw [original.fields.2.2.2.1]
      exact legal
  | output original _ _ _ =>
    cases original with
    | step native _ _ _ _ _ positive =>
      unfold OutputStatement.finish at positive ⊢
      split at positive
      · exact False.elim (positive rfl)
      · rename_i allowed
        rw [ite_eq_right allowed]
        unfold Basic.finish at positive
        dsimp only at positive
        split at positive
        · exact False.elim (positive rfl)
        · rename_i advance
          exact finished legal (Nat.lt_of_not_ge advance)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
