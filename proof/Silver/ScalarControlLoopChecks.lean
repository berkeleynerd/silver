module

public import Silver.ScalarControlLoopHeader

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
open Compose Predicate ApplicationPackages PackageBindings

def definite : Loops.Header → Bool
  | .counted _ lower upper => Integer.loopDefinite lower.bounds upper.bounds
  | .range _ bounds => Integer.loopDefinite (.singleton bounds.lower) (.singleton bounds.upper)
  | .array _ _ => true

/-- Counted bounds contribute both operand reads to the incoming scan.
Array and range headers carry the incoming observations into the body. -/
def readEffect {file} (s : Site file) : Loops.Header → ScalarReadEffects.ReadEffect
  | .counted _ lower upper =>
    let effect := fun (v : CheckedInteger) => ReadEffects.complete ⟨s.ctx, s.catalog, none⟩
      (.integer v.original.value.term) v.original.value.entries
    ScalarReadEffects.unionReads s.before.readEffect (ScalarReadEffects.unionReads (effect lower) (effect upper))
  | .range _ _ | .array _ _ => s.before.readEffect

def reads {file} (s : Site file) (header : Loops.Header) : StateSet := (readEffect s header).stateReads

theorem readEffect_stateReads {file} (s : Site file) (header : Loops.Header) :
    (readEffect s header).stateReads = reads s header := rfl

structure Checks {file} (s : Site file) (header : Loops.Header) (out : Result) : Prop where
  operands : header.Operands file s.ctx
  checked : header.check s.ctx s.bodies (s.ctx.flow s.before.scan.facts) (s.ctx.scalarNames.length + 1) = true
  bounds : out.bounds = header.bounds
  definiteEq : out.definite = definite header
  input : out.input = (s.positioned out.input.scan.position).withReadEffect (readEffect s header)

theorem Site.space {file} {s : Site file} {scanner}
    (allowed : s.allowed scanner = true) (limit : s.ctx.scalarNames.length ≤ ScalarExpression.maxBindings) :
    s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit := by
  have spare : s.ctx.scalarNames.length ≠ ScalarExpression.maxBindings :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp allowed).2
  change s.ctx.scalarNames.length + 1 ≤ ScalarExpression.maxBindings
  omega

private theorem captured (bounds : Integer.Interval) (ordered : bounds.lower ≤ bounds.upper) :
    Integer.loopBounds (.singleton bounds.lower) (.singleton bounds.upper) = bounds ∧
    Integer.loopDefinite (.singleton bounds.lower) (.singleton bounds.upper) = true := by
  have singletonLive (x : Int) : (Integer.Interval.singleton x).isEmpty = false := by
    simp [Integer.Interval.isEmpty, Integer.Interval.singleton]
  have normalized : bounds.normalize = bounds := by
    unfold Integer.Interval.normalize
    exact ite_eq_right (fun reversed => (Int.not_lt_of_ge ordered) (of_decide_eq_true reversed))
  constructor
  · simp only [Integer.loopBounds, singletonLive, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    exact normalized
  · unfold Integer.loopDefinite
    rw [singletonLive, singletonLive]
    change decide (bounds.lower ≤ bounds.upper) = true
    exact decide_eq_true ordered

private theorem component_bounds (item : ArrayBindings.Binding) :
    item.componentBounds = item.viewDescriptor.componentBounds := by
  unfold ArrayBindings.Binding.viewDescriptor
  split <;> rfl

attribute [local irreducible] Counted.readBounds loopFirst loopNameAfter loopArrayTarget loopRange ReadEffects.complete

/-- The opening token keeps the outer scan and the read effects of both
counted operands. The bounds are checked before any body widening. -/
theorem Selected.checks {file : OriginalFile} {s : Site file} {header out}
    (picked : Selected s header out) (body : s.ctx.elaborating = false)
    (arrays : s.ctx.ArraysReady file.prefixBytes)
    (space : s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit) : Checks s header out := by
  cases picked with
  | array form allowed =>
    exact ⟨trivial, loopArrayReady body arrays space allowed,
      component_bounds s.iterable, rfl, rfl⟩
  | @range parsed form present source =>
    have raw := loopRange_of_at source
    have shape := congrArg ScalarExpression.Result.bounds raw
    have safe := loopRange_safe arrays present
    change (loopRange file.prefixBytes s.ctx s.before.scan).bounds = parsed.shape at shape
    rw [shape] at safe
    obtain ⟨bounds, definiteEq⟩ := captured parsed.shape safe.2
    exact ⟨trivial, decide_eq_true safe.1, shape.trans bounds.symm, definiteEq.symm, rfl⟩
  | @counted r form noRange source =>
    obtain ⟨operands, check, bounds, sure, _, _⟩ := source.header_facts
      (loopReverse file.prefixBytes s.before.scan) (s.ctx.scalarNames.length + 1) s.before
    refine ⟨operands, check, bounds.symm, sure.symm, ?_⟩
    have position : s.countedResult.input.scan.position = s.pair.opening file.prefixBytes := rfl
    rw [position]
    have effect := source.read_effect s.before
    simp only [Site.countedResult, Counted.Bounds.input, Site.positioned, Counted.Reading.header, readEffect,
      ApplicationScan.readEffect_withReadEffect] at effect ⊢
    rw [effect]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
