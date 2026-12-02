module

public import Silver.ScalarWorkerStatementCalls
public import Silver.ScalarControlLoopStatement

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ControlNative ConditionNative ConditionNative.Reached
open ScalarExpression.Native ApplicationPackages

attribute [local irreducible] NativeInput.callsAt reachedSource integerResult

/-- A counted loop calls the Integer worker twice at the original executable
context. The independent policy mask hides the newly declared loop binder. -/
def countedBounds {file} (w : PhysicalWorkers) (ctx : Predicate.Native.Context) (s : Loop.Site file) (p : Nat) :
    Counted.Bounds :=
  let input := bodyInputs file.prefixBytes ctx s.catalog ⟨s.binder, Counted.mode, none⟩
  let bound := w.integerAt input s.before.scan.facts
  let low := bound p
  ⟨low, bound (Counted.upperStart file.prefixBytes low.after)⟩

def loopFrame {file} (ctx : Predicate.Native.Context) (s : Loop.Site file) : OperandFrame file :=
  ⟨ctx, ArrayBindings.InitializerCells.ofList [], s.catalog, ⟨s.binder, Counted.mode, none⟩, s.before.scan.facts,
    s.ctx.flow, s.bodies, s.lengths⟩

theorem counted_bounds {file} (lib : PhysicalLibrary) (ctx : Predicate.Native.Context) (s : Loop.Site file)
    (model : ctx.model = s.ctx) (calls : (loopFrame ctx s).Agreement lib) {p} (cursor : Position file p) :
    countedBounds lib.toPhysicalWorkers ctx s p =
      Counted.readBounds file s.ctx s.catalog s.binder s.before.scan.facts s.bodies s.lengths p := by
  let r := loopFrame ctx s
  let bound := Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths
  have same : r.reference.integer = bound := by
    funext q
    change (NativeInput.callsAt file ctx.model s.catalog ⟨s.binder, Counted.mode, none⟩ s.before.scan.facts
      s.ctx.flow s.bodies s.lengths).integer q = (NativeInput.callsAt file s.ctx s.catalog
      ⟨s.binder, Counted.mode, none⟩ s.before.scan.facts s.ctx.flow s.bodies s.lengths).integer q
    rw [model]
  have low : lib.integerAt r.inputs r.facts p = bound p := (calls.atPosition cursor).1.trans (congrFun same p)
  have after := r.integerPosition cursor
  change Position file (r.reference.integer p).after at after
  rw [same] at after
  have high := (calls.atPosition (after.token ".." false (by decide))).1
  change (⟨lib.integerAt r.inputs r.facts p, lib.integerAt r.inputs r.facts
    (Counted.upperStart file.prefixBytes (lib.integerAt r.inputs r.facts p).after)⟩ : Counted.Bounds) =
    ⟨bound p, bound (Counted.upperStart file.prefixBytes (bound p).after)⟩
  rw [low]
  exact congrArg (Counted.Bounds.mk (bound p)) (high.trans (congrFun same _))

def loopHeader {file} (w : PhysicalWorkers) (ctx : Predicate.Native.Context) (scanner : Loop.Scanner) (s : Loop.Site file) :
    Option Loop.Result :=
  if !s.allowed scanner then none
  else if loopIsArray file.prefixBytes s.before.scan then
    if loopArrayAllowed file.prefixBytes s.ctx s.before.scan then Loop.finish s.before s.arrayResult else none
  else if (loopRange file.prefixBytes s.ctx s.before.scan).after ≠ 0 then Loop.finish s.before s.rangeResult
  else
    let pair := countedBounds w ctx s (loopLowerPosition file.prefixBytes s.before.scan)
    Loop.finish s.before ⟨pair.input file.prefixBytes s.before, Integer.loopBounds pair.low.bounds pair.high.bounds,
      Integer.loopDefinite pair.low.bounds pair.high.bounds⟩

attribute [local irreducible] countedBounds Counted.readBounds Loop.finish loopRange loopIsArray

theorem loop_header {file} (lib : PhysicalLibrary) (ctx : Predicate.Native.Context) (scanner : Loop.Scanner) (s : Loop.Site file)
    (model : ctx.model = s.ctx) (first : file.first ≤ s.before.scan.position)
    (bound : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (reads : s.allowed scanner = true → (loopFrame ctx s).Agreement lib) :
    loopHeader lib.toPhysicalWorkers ctx scanner s = Loop.read scanner s := by
  unfold loopHeader Loop.read
  by_cases permitted : s.allowed scanner = true
  · simp only [permitted, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases array : loopIsArray file.prefixBytes s.before.scan = true
    · simp only [ite_eq_left array]
    · simp only [ite_eq_right array]
      by_cases range : (loopRange file.prefixBytes s.ctx s.before.scan).after ≠ 0
      · simp only [ite_eq_left range]
      · have cursor : Position file (loopLowerPosition file.prefixBytes s.before.scan) := by
          by_cases failed : loopLowerPosition file.prefixBytes s.before.scan = 0
          · exact Or.inl failed
          · exact Or.inr ⟨Nat.le_trans first (Nat.le_of_lt (Loop.counted_start (Bool.eq_false_iff.mpr array) bound failed)),
              loopLowerPosition_bound ..⟩
        have pair := counted_bounds lib ctx s model (reads permitted) cursor
        simp only [ite_eq_right range, Loop.Site.countedResult, Loop.Site.pair, pair]
  · simp only [Bool.eq_false_iff.mpr permitted, Bool.not_false, ↓reduceIte]

def loopStatement {file} (w : PhysicalWorkers) (ctx : Predicate.Native.Context) (scanner : Loop.Scanner)
    (s : Loop.Site file) (calls : Loop.ChildCalls scanner) : ApplicationScan :=
  match loopHeader w ctx scanner s with
  | none => Basic.invalid s.before
  | some r =>
    let inside := calls.run s r
    if !Loop.childAllowed s.before inside scanner then Basic.invalid s.before else
    let result := Loop.ending s r inside
    if result.scan.position ≤ s.before.scan.position ∨ !Loop.outerAllowed calls s.ctx result then Basic.invalid s.before
    else result

theorem loop_statement {file} (lib : PhysicalLibrary) (ctx : Predicate.Native.Context) (scanner : Loop.Scanner)
    (s : Loop.Site file) (calls : Loop.ChildCalls scanner) (model : ctx.model = s.ctx)
    (first : file.first ≤ s.before.scan.position) (bound : s.before.scan.position ≤ file.prefixBytes.length + 1)
    (reads : s.allowed scanner = true → (loopFrame ctx s).Agreement lib) :
    loopStatement lib.toPhysicalWorkers ctx scanner s calls = Loop.statement scanner s calls := by
  unfold loopStatement Loop.statement
  rw [loop_header lib ctx scanner s model first bound reads]
  cases Loop.read scanner s <;> rfl

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
