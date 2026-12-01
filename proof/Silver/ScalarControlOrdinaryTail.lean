module

public import Silver.ScalarControlOrdinaryNative
public import Silver.ScalarControlBlockAppend

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative ApplicationPackages Packages ControlBlocks

/-- The first Read_Body statement runs even before the tail's stop test.
Every later call is guarded by the physical At_Body_Stop result. -/
inductive Trace (calls : Calls) (scope : Scope) (stop : BodyStop) :
    Bool → ApplicationScan → List ApplicationScan → ApplicationScan → Prop
  | done {before} (present : before.scan.position ≠ 0)
      (stopped : atBodyStop scope.text before.scan.position stop = true) :
      Trace calls scope stop false before [] before
  | cons {required before rest last} (present : before.scan.position ≠ 0)
      (permits : required = true ∨ atBodyStop scope.text before.scan.position stop = false)
      (advance : before.scan.position < (calls.statement scope before).scan.position)
      (following : Trace calls scope stop false (calls.statement scope before) rest last) :
      Trace calls scope stop required before (calls.statement scope before :: rest) last

structure TailLaws (calls : Calls) (scope : Scope) (domain : ApplicationScan → Prop) : Prop where
  statement : ∀ a, domain a → calls.statement scope a = model calls {scope, before := a} dispatch
  modelBody : ∀ a stop, domain a → calls.tailModel scope a stop =
    model calls {scope, before := a, stop} tailModelBody
  tailPost : ∀ a stop, domain a → calls.tail scope a stop = calls.tailModel scope a stop
  readBody : ∀ a stop, domain a → calls.read scope a stop = execute calls {scope, before := a, stop} readFunction
  closed : ∀ a, domain a → a.scan.position < (calls.statement scope a).scan.position → domain (calls.statement scope a)
  bounded : ∀ a, domain a → a.scan.position ≤ scope.text.length + 1
  progress : ∀ a, domain a → (calls.statement scope a).scan.position ≠ 0 →
    a.scan.position < (calls.statement scope a).scan.position

private theorem model_trace {calls scope domain} (laws : TailLaws calls scope domain)
    (stop : BodyStop) (before : ApplicationScan) (legal : domain before)
    (accepted : (calls.tailModel scope before stop).scan.position ≠ 0) :
    ∃ items, Trace calls scope stop false before items (calls.tailModel scope before stop) := by
  have equation := (laws.modelBody before stop legal).trans (tail_eq calls {scope, before, stop})
  by_cases zero : before.scan.position = 0
  · rw [equation, ite_eq_left zero] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right zero] at equation
  by_cases stopped : atBodyStop scope.text before.scan.position stop = true
  · rw [ite_eq_left stopped] at equation
    exact ⟨[], equation ▸ .done zero stopped⟩
  rw [ite_eq_right stopped] at equation
  let next := calls.statement scope before
  change calls.tailModel scope before stop =
    (if next.scan.position ≤ before.scan.position then Basic.invalid next else calls.tailModel scope next stop) at equation
  by_cases stalled : next.scan.position ≤ before.scan.position
  · rw [equation, ite_eq_left stalled] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right stalled] at equation
  have advance : before.scan.position < next.scan.position := Nat.lt_of_not_ge stalled
  have validNext := laws.closed before legal advance
  have upper := laws.bounded next validNext
  have less : scope.text.length + 1 - next.scan.position < scope.text.length + 1 - before.scan.position := by omega
  obtain ⟨items, following⟩ := model_trace laws stop next validNext (equation ▸ accepted)
  exact ⟨next :: items, equation ▸ .cons zero (.inr (Bool.eq_false_iff.mpr stopped)) advance following⟩
termination_by scope.text.length + 1 - before.scan.position
decreasing_by assumption

theorem TailLaws.tail_trace {calls scope domain} (laws : TailLaws calls scope domain)
    {before : ApplicationScan} {stop : BodyStop} (legal : domain before)
    (accepted : (calls.tail scope before stop).scan.position ≠ 0) :
    ∃ items, Trace calls scope stop false before items (calls.tail scope before stop) := by
  rw [laws.tailPost before stop legal] at accepted ⊢
  exact model_trace laws stop before legal accepted

theorem TailLaws.read_trace {calls scope domain} (laws : TailLaws calls scope domain)
    {before : ApplicationScan} {stop : BodyStop} (legal : domain before)
    (accepted : (calls.read scope before stop).scan.position ≠ 0) :
    ∃ items, Trace calls scope stop true before items (calls.read scope before stop) := by
  have equation := (laws.readBody before stop legal).trans (read_eq calls {scope, before, stop})
  let next := calls.statement scope before
  change calls.read scope before stop =
    (if next.scan.position = 0 then Basic.invalid next else calls.tail scope next stop) at equation
  by_cases zero : next.scan.position = 0
  · rw [equation, ite_eq_left zero] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right zero] at equation
  have present : before.scan.position ≠ 0 := by
    intro missing
    apply zero
    change (calls.statement scope before).scan.position = 0
    rw [laws.statement before legal, dispatch_eq, ite_eq_left missing]
    rfl
  have advance := laws.progress before legal zero
  obtain ⟨items, following⟩ := laws.tail_trace (laws.closed before legal advance) (equation ▸ accepted)
  exact ⟨next :: items, equation ▸ .cons present (.inl rfl) advance following⟩

theorem Trace.terminal {calls scope stop required before items after}
    (source : Trace calls scope stop required before items after) :
    after.scan.position ≠ 0 ∧ atBodyStop scope.text after.scan.position stop = true ∧
      before.scan.position ≤ after.scan.position ∧ (required = true → before.scan.position < after.scan.position) := by
  induction source with
  | done present stopped => exact ⟨present, stopped, Nat.le_refl _, fun h => Bool.noConfusion h⟩
  | cons _ _ advanced _ ih => exact ⟨ih.1, ih.2.1, Nat.le_trans (Nat.le_of_lt advanced) ih.2.2.1,
      fun _ => Nat.lt_of_lt_of_le advanced ih.2.2.1⟩

/-- Interpret each actually visited statement at its exact predecessor. The
empty tail keeps the complete terminal scan, including unconsumed stop and
both masks. The supplied block property can bundle the caller's role, binder
layout and declaration-prefix requirements. -/
theorem Trace.composition {calls scope stop required before items after} {file : OriginalFile}
    {bodies : Bodies} {layout : FrameLayout} {lengths : ConditionGrammar file.prefixBytes}
    (source : Trace calls scope stop required before items after)
    {domain : ApplicationScan → Prop} (legal : domain before)
    (closed : ∀ a, domain a → a.scan.position < (calls.statement scope a).scan.position → domain (calls.statement scope a))
    {property : Block → Prop} (empty : property .empty)
    (append : ∀ {first rest}, property first → property rest → property (first.append rest))
    (step : ∀ a, domain a → a.scan.position ≠ 0 → a.scan.position < (calls.statement scope a).scan.position →
      ∃ code, Composition file scope.ctx scope.catalog bodies layout lengths a code (calls.statement scope a) ∧ property code) :
    ∃ code, Composition file scope.ctx scope.catalog bodies layout lengths before code after ∧ property code := by
  induction source with
  | done => exact ⟨.empty, .empty, empty⟩
  | @cons _ before _ _ present _ advanced _ ih =>
    obtain ⟨head, headRead, headProperty⟩ := step before legal present advanced
    obtain ⟨tail, tailRead, tailProperty⟩ := ih (closed before legal advanced)
    exact ⟨head.append tail, headRead.append tailRead, append headProperty tailProperty⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
