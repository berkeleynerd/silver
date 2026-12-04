module

public import Silver.ScalarControlCounted
public import Silver.ApplicationScanReads

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Counted
open Compose Predicate PackageBindings ApplicationPackages ScalarExpression.Native

structure Bounds where
  low : FullResult
  high : FullResult

def upperStart (text : Source) (afterLow : Nat) : Nat := fixedAfter text afterLow ".." false

noncomputable def readBounds (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (binder : NameSpan) (facts : ActiveFlow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (p : Nat) : Bounds :=
  let bound := read file ctx catalog binder none facts bodies lengths
  let low := bound p
  ⟨low, bound (upperStart file.prefixBytes low.after)⟩

def Bounds.opening (pair : Bounds) (text : Source) : Nat := fixedAfter text pair.high.after "loop" true

def Bounds.input (pair : Bounds) (text : Source) (before : ApplicationScan) : ApplicationScan :=
  ({before with scan := {before.scan with position := pair.opening text}}).withReadEffect
    (ScalarReadEffects.unionReads before.readEffect (ScalarReadEffects.unionReads pair.low.reads pair.high.reads))

structure Reading where
  lower : CheckedInteger
  upper : CheckedInteger

def Reading.header (r : Reading) (reverse : Bool) : Loops.Header := .counted reverse r.lower r.upper

structure Reading.At (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (binder : NameSpan) (facts : ActiveFlow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (p : Nat) (pair : Bounds) (r : Reading) : Prop where
  low : Counted.At file ctx catalog binder none facts bodies lengths p r.lower pair.low
  high : Counted.At file ctx catalog binder none facts bodies lengths
    (upperStart file.prefixBytes pair.low.after) r.upper pair.high

theorem read_zero (file : OriginalFile) (ctx catalog binder watch facts bodies lengths) :
    read file ctx catalog binder watch facts bodies lengths 0 = fullInvalid :=
  ArrayWriteNative.integer_zero ..

attribute [local irreducible] read reachedSource ReadEffects.complete

/-- A successful LOOP token entails that both native reads succeeded. The
second cursor is the token after the first operand's actual closing byte. -/
theorem readBounds_original {file : OriginalFile} {ctx catalog binder facts bodies lengths p}
    (readers : (reachedSource file ctx catalog binder (fun f => ctx.flow f) bodies lengths).Valid
      ctx (fun f => ctx.flow f) bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (opened : (readBounds file ctx catalog binder facts bodies lengths p).opening file.prefixBytes ≠ 0) :
    ∃ r, Reading.At file ctx catalog binder facts bodies lengths p (readBounds file ctx catalog binder facts bodies lengths p) r := by
  let bound := read file ctx catalog binder none facts bodies lengths
  let low := bound p
  let q := upperStart file.prefixBytes low.after
  have highLive : (bound q).after ≠ 0 := fixedAfter_nonzero opened
  have delimiter : q ≠ 0 := by
    intro zero
    apply highLive
    change (read file ctx catalog binder none facts bodies lengths q).after = 0
    rw [zero, read_zero]
    rfl
  have lowLive : low.after ≠ 0 := fixedAfter_nonzero delimiter
  obtain ⟨lower, first⟩ := read_original readers compatible within started bounded lowLive
  have raw : low.after = lower.original.after := congrArg (fun v : FullResult => v.after) first.resultEq
  have lowBound : low.after ≤ file.prefixBytes.length + 1 := by rw [raw]; exact first.bounded
  have advance := Expressions.model_fixed_advances file.prefixBytes low.after ".." false lowBound (by decide) delimiter
  have qStart : file.first ≤ q := by
    change file.first ≤ fixedAfter file.prefixBytes low.after ".." false
    exact Nat.le_trans started (Nat.le_of_lt (Nat.lt_trans (raw.symm ▸ first.advance) advance))
  have qBound : q ≤ file.prefixBytes.length + 1 := fixedAfter_result_bound _ _ ".." false (by decide)
  obtain ⟨upper, second⟩ := read_original readers compatible within qStart qBound highLive
  exact ⟨⟨lower, upper⟩, first, second⟩

/-- The semantic loop header uses exactly these two source operands. Its
opening scan retains both nested state-read sets and all incoming writes. -/
theorem Reading.At.header_facts {file : OriginalFile} {ctx catalog binder facts bodies lengths p pair r}
    (source : Reading.At file ctx catalog binder facts bodies lengths p pair r) (reverse : Bool) (index : Nat)
    (before : ApplicationScan) :
    (r.header reverse).Operands file ctx ∧
    (r.header reverse).check ctx bodies (ctx.flow facts) index = true ∧
    (r.header reverse).bounds = Integer.loopBounds pair.low.bounds pair.high.bounds ∧
    Integer.loopDefinite r.lower.bounds r.upper.bounds = Integer.loopDefinite pair.low.bounds pair.high.bounds ∧
    (pair.input file.prefixBytes before).reads = stateUnion before.reads
      (stateUnion (ReadEffects.complete ⟨ctx, catalog, none⟩ (.integer r.lower.original.value.term)
          r.lower.original.value.entries).stateReads
        (ReadEffects.complete ⟨ctx, catalog, none⟩ (.integer r.upper.original.value.term)
          r.upper.original.value.entries).stateReads) ∧
    (pair.input file.prefixBytes before).writes = before.writes := by
  refine ⟨⟨⟨p, source.low.source⟩, ⟨_, source.high.source⟩⟩, ?_, ?_⟩
  · simp only [Reading.header, Loops.Header.check, source.low.inferred, source.high.inferred, decide_true, Bool.true_and]
  · simp only [Bounds.input, Reading.header, Loops.Header.bounds, source.low.resultEq, source.high.resultEq,
      ArrayWriteNative.resultOf, ApplicationScan.withReadEffect, ApplicationScan.readEffect, ScalarReadEffects.unionReads, and_self]

/-- A counted header unions the incoming observations with the original
lower and upper operand reads before entering the loop body. -/
theorem Reading.At.read_effect {file : OriginalFile} {ctx catalog binder facts bodies lengths p pair r}
    (source : Reading.At file ctx catalog binder facts bodies lengths p pair r) (before : ApplicationScan) :
    (pair.input file.prefixBytes before).readEffect = ScalarReadEffects.unionReads before.readEffect
      (ScalarReadEffects.unionReads
        (ReadEffects.complete ⟨ctx, catalog, none⟩ (.integer r.lower.original.value.term) r.lower.original.value.entries)
        (ReadEffects.complete ⟨ctx, catalog, none⟩ (.integer r.upper.original.value.term) r.upper.original.value.entries)) := by
  simp only [Bounds.input, ApplicationScan.readEffect_withReadEffect, source.low.resultEq, source.high.resultEq,
    ArrayWriteNative.resultOf]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Counted
