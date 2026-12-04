module

public import Silver.ScalarControlLoopChecks

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Counted
open Compose Predicate PackageBindings ApplicationPackages

noncomputable def checkedAt (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (binder : NameSpan) (facts : ActiveFlow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (p : Nat) : Option CheckedInteger :=
  checkInteger ((reachedSource file ctx catalog binder ctx.flow bodies lengths).integer mode facts)
    (callerAt ctx) bodies p (ctx.flow facts)

theorem At.checked {file ctx catalog binder watch facts bodies lengths p value result}
    (source : At file ctx catalog binder watch facts bodies lengths p value result) (bound : p ≤ file.prefixBytes.length + 1) :
    checkedAt file ctx catalog binder facts bodies lengths p = some value := by
  let g := (reachedSource file ctx catalog binder ctx.flow bodies lengths).integer mode facts
  have raw := (g.recognizes bound).mpr source.parsed
  have inferred := source.inferred
  unfold Loops.infer at inferred
  change checkInteger g (callerAt ctx) bodies p (ctx.flow facts) = _
  simp only [checkInteger, raw, bind, Option.bind_some, inferred]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Counted

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
open Compose Predicate PackageBindings ApplicationPackages

/-- The syntax selected at a loop opening retains the actual OF binding,
the original Range shape or the two checked source operands at their cursors. -/
noncomputable def Site.header {file} (s : Site file) : Option Loops.Header :=
  let text := file.prefixBytes
  let scan := s.before.scan
  let reverse := loopReverse text scan
  if loopIsArray text scan then some (.array reverse s.iterable.viewDescriptor)
  else if (loopRange text s.ctx scan).after ≠ 0 then some (.range reverse (loopRange text s.ctx scan).bounds)
  else do
    let operand := Counted.checkedAt file s.ctx s.catalog s.binder scan.facts s.bodies s.lengths
    let low ← operand (loopLowerPosition text scan)
    let high ← operand (Counted.upperStart text s.pair.low.after)
    return .counted reverse low high

theorem Selected.header_read {file : OriginalFile} {s : Site file} {h r} (source : Selected s h r) :
    s.header = some h := by
  cases source with
  | array form allowed => simp only [Site.header, form, ite_true]
  | range form present parsed =>
    have shape := congrArg ScalarExpression.Result.bounds (loopRange_of_at parsed)
    simp only [Site.header, form, Bool.false_eq_true, ite_false, ite_eq_left present, shape]
  | counted form absent parsed =>
    have low := parsed.low.checked (loopLowerPosition_bound _ _)
    have high := parsed.high.checked (fixedAfter_result_bound _ _ ".." false (by decide))
    simp only [Site.header, form, Bool.false_eq_true, ite_false, absent, ne_eq, not_true_eq_false,
      low, bind, Option.bind_some, high]
    rfl

theorem Selected.header_unique {file : OriginalFile} {s : Site file} {a b r other}
    (one : Selected s a r) (two : Selected s b other) : a = b :=
  Option.some.inj (one.header_read.symm.trans two.header_read)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
