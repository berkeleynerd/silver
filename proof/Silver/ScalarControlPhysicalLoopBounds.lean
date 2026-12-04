module

public import Silver.ScalarInitializerBodyPhysicalFrame
public import Silver.ScalarControlLoopNativeFlow
public import Silver.ScalarControlOriginalLoop

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
open Compose Predicate ApplicationPackages Initializers Initializers.MainPhysical ConditionNative.Reached

private theorem counted_position {file : OriginalFile} {ctx catalog binder watch facts bodies lengths q value}
    (original : Counted.At file ctx catalog binder watch facts bodies lengths q value
      (Counted.read file ctx catalog binder watch facts bodies lengths q)) : q ≠ 0 := by
  intro zero
  subst q
  have tail := congrArg (fun n : ScalarExpression.Native.FullResult => n.after) original.resultEq
  rw [Counted.read_zero] at tail
  change 0 = value.original.after at tail
  exact (Nat.ne_of_gt original.advance) tail.symm

attribute [local irreducible] Counted.read NativeInput.callsAt

/-- A selected counted loop starts the second physical integer reader just
after the delimiter following the first read. Both reads retain the outer
flow and use the copied binder span and mutable-array-element mode. -/
theorem Loop.Selected.workerBounds {file : OriginalFile} {s : Loop.Site file} {h r scanner}
    {lib : PhysicalLibrary} {c : Predicate.Native.Context}
    (selected : Loop.Selected s h r) (permitted : s.allowed scanner = true)
    (same : c.model = s.ctx) (canonical : s.lengths = initializerLengths file.prefixBytes s.ctx)
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file c s.catalog s.bodies s.before.scan.facts)
    (arrays : s.ctx.ArraysReady file.prefixBytes) (first : file.first ≤ s.before.scan.position)
    (bound : s.before.scan.position ≤ file.prefixBytes.length + 1) : r.bounds.Bounded := by
  apply selected.bounds_bounded arrays
  intro notArray notRange
  cases selected with
  | array form _ => rw [form] at notArray; contradiction
  | range _ present _ => exact False.elim (present notRange)
  | @counted pair form _ original =>
    let p := loopLowerPosition file.prefixBytes s.before.scan
    let q := Counted.upperStart file.prefixBytes s.pair.low.after
    have startedAt (cursor : Nat) (value : CheckedInteger)
        (atCursor : Counted.At file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths cursor value
          (Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths cursor)) : cursor ≠ 0 :=
      counted_position atCursor
    have left : p ≠ 0 := startedAt p pair.lower original.low
    have right : q ≠ 0 := startedAt q pair.upper original.high
    have starts : file.first ≤ p := Nat.le_trans first (Nat.le_of_lt (Loop.counted_start form bound left))
    have follows : s.pair.low.after = pair.lower.original.after :=
      congrArg (fun n : ScalarExpression.Native.FullResult => n.after) original.low.resultEq
    have upper := Expressions.model_fixed_advances file.prefixBytes s.pair.low.after ".." false
      (follows ▸ original.low.bounded) (by decide) right
    have next : file.first ≤ q := Nat.le_trans starts (Nat.le_of_lt (Nat.lt_trans (follows ▸ original.low.advance) upper))
    have typed (cursor : Nat) (started : file.first ≤ cursor) (within : cursor ≤ file.prefixBytes.length + 1) :
        (Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths cursor).bounds.Bounded := by
      unfold Counted.read
      rw [canonical, ← same]
      exact (frame.returns ⟨s.binder, Counted.mode, none⟩ (Or.inr (Loop.binder_valid permitted)) True.intro cursor started within).1
    exact ⟨typed p starts (loopLowerPosition_bound ..), typed q next (fixedAfter_result_bound _ _ ".." false (by decide))⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative
