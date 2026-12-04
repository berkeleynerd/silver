module

public import Silver.ScalarCallNativeInputMeaning

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate PackageBindings

private theorem inputAt_declarations {file c mask facts model a b ints conds formal p v}
    (same : SameDeclarations a b) (source : ReachedInputAt file c mask facts model a ints conds formal p v) :
    ReachedInputAt file c mask facts model b ints conds formal p v := by
  cases source with
  | array pos clear read => exact .array pos clear read
  | boolean pos scalar kind read => exact .boolean pos scalar kind read
  | integer pos scalar kind read checked nonempty included =>
    exact .integer pos scalar kind read (by rwa [← checkAt_declarations _ _ same]) nonempty included

private theorem inputs_declarations (file : OriginalFile) (ctx mask facts model ints conds)
    {a b : Bodies} (same : SameDeclarations a b) :
    reachedInputs file ctx mask facts model a ints conds = reachedInputs file ctx mask facts model b ints conds := by
  have checker (entries : List (Entry ExpressionActual)) := checkAt_declarations (expressionActualOps (callerAt ctx)) entries same
  have read : readReachedInput file ctx mask facts model a ints conds = readReachedInput file ctx mask facts model b ints conds := by
    funext f p
    simp only [readReachedInput, checker]
  have atCursor : ReachedInputAt file ctx mask facts model a ints conds = ReachedInputAt file ctx mask facts model b ints conds := by
    funext f p v
    exact propext ⟨inputAt_declarations same, inputAt_declarations (fun id => (same id).symm)⟩
  simp only [reachedInputs, read, atCursor]

private theorem text_declarations (ctx : ParseContext) (integers : ActiveFlow → Grammar text IntegerOperand) (kind model)
    {a b : Bodies} (same : SameDeclarations a b) : reachedText ctx integers kind model a = reachedText ctx integers kind model b := by
  have checker (entries : List (Entry ExpressionActual)) := checkAt_declarations (expressionActualOps (callerAt ctx)) entries same
  simp only [reachedText, readTextCondition, TextConditionAt, checker]

private theorem level_declarations (file : OriginalFile) (ctx catalog mask model lengths) (previous : ReachedReaders file.prefixBytes)
    {a b : Bodies} (same : SameDeclarations a b) :
    reachedLevel file ctx catalog mask model a lengths previous = reachedLevel file ctx catalog mask model b lengths previous := by
  have inputs (facts) : previous.atFlow (file := file) ctx mask model a facts = previous.atFlow ctx mask model b facts := by
    simp only [ReachedReaders.atFlow, inputs_declarations file ctx mask facts model _ _ same]
  have checker (entries : List (Entry ExpressionActual)) := checkAt_declarations (expressionActualOps (callerAt ctx)) entries same
  have flags : opaqueOutcomes ctx model a = opaqueOutcomes ctx model b := by
    funext facts value
    simp only [opaqueOutcomes, checker]
  have scalar : scalarOutcomes ctx model a = scalarOutcomes ctx model b := by
    funext facts value
    simp only [scalarOutcomes, checker]
  simp only [reachedLevel, inputs, reachedFlags, flags, reachedScalar, scalar, text_declarations _ _ _ _ same]

/-- On every source cursor the entire reached grammar inspects only the formal
slots and signatures. This includes recursive inputs, physical condition
flows and the source predicates of both successful and rejected readers. -/
theorem reachedSource_declarations (file : OriginalFile) (ctx catalog mask model lengths)
    {a b : Bodies} (same : SameDeclarations a b) :
    reachedSource file ctx catalog mask model a lengths = reachedSource file ctx catalog mask model b lengths := by
  unfold reachedSource
  generalize file.prefixBytes.length + 2 = fuel
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    simp only [reachedDepth, ih, level_declarations file ctx catalog mask model lengths _ same]

/-- The complete invocation returns the same counters, masks, bounds, cursors
and branches when the declaration checker uses the physical catalogue. -/
theorem NativeInput.callsAt_declarations (file : OriginalFile) (ctx catalog policy facts model lengths)
    {a b : Bodies} (same : SameDeclarations a b) :
    NativeInput.callsAt file ctx catalog policy facts model a lengths = NativeInput.callsAt file ctx catalog policy facts model b lengths := by
  let origin : ReadEffects.Context := ⟨ctx, catalog, policy.watch⟩
  have integer (r : Option (Parsed IntegerOperand)) : integerResult origin a (model facts) r = integerResult origin b (model facts) r := by
    cases r with
    | none => rfl
    | some v => simp only [integerResult, checkAt_declarations _ _ same]
  dsimp only [origin] at integer
  simp only [NativeInput.callsAt, reachedSource_declarations file ctx catalog policy.mask model lengths same,
    NativeInput.concrete, integer]

end Silver.ScalarFunctions.Occurrence.Mixed
