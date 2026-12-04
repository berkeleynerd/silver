module

public import Silver.ScalarCallReachedRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Compose PackageBindings

def nominalMasked (file : OriginalFile) (ctx : ParseContext) (policy : NameSpan) (p : Nat) : Bool :=
  let first := skipAt file.prefixBytes p
  let name : NameSpan := ⟨first, nameAfter file.prefixBytes first⟩
  sameName file.text name policy || sameName file.text name ⟨ctx.maskFirst, ctx.maskAfter⟩

def arrayInput (typeId : Nat) (item : ArrayBindings.Binding) (after : Nat) : ParsedInput ReadExpression :=
  ⟨after, .atom (.array typeId item.viewDescriptor)⟩

/-- The original input selected by `Read_Function_Input`. A positive nominal
type selects one visible whole-array name. Otherwise the formal selects the
whole reached condition or an Integer expression in the caller's array mode. -/
inductive ReachedInputAt (file : OriginalFile) (ctx : ParseContext) (mask : NameSpan) (facts : ActiveFlow)
    (model : ActiveFlow → Flow) (bodies : Bodies) (ints : Grammar file.prefixBytes IntegerOperand)
    (conds : ConditionGrammar file.prefixBytes) (f : FunctionBindings.Formal) (p : Nat) : ParsedInput ReadExpression → Prop
  | array {item after} : p ≠ 0 → nominalMasked file ctx mask p = false →
      ArrayActualAt file.prefixBytes ctx p f.typeId item after →
      ReachedInputAt file ctx mask facts model bodies ints conds f p (arrayInput f.typeId item after)
  | boolean {r} : p ≠ 0 → f.typeId = 0 → f.kind = .boolean → conds.At facts p r →
      ReachedInputAt file ctx mask facts model bodies ints conds f p (r.original.input ExpressionActual.boolean)
  | integer {r bounds} : p ≠ 0 → f.typeId = 0 → f.kind = .integer → ints.At p r →
      r.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) r.value.entries bodies) (model facts) = some bounds →
      bounds.isEmpty = false → bounds.included f.bounds = true →
      ReachedInputAt file ctx mask facts model bodies ints conds f p (r.input ExpressionActual.integer)

def readReachedInput (file : OriginalFile) (ctx : ParseContext) (mask : NameSpan) (facts : ActiveFlow)
    (model : ActiveFlow → Flow) (bodies : Bodies) (ints : Grammar file.prefixBytes IntegerOperand)
    (conds : ConditionGrammar file.prefixBytes) (f : FunctionBindings.Formal) (p : Nat) : Option (ParsedInput ReadExpression) :=
  if p = 0 then none
  else if f.typeId ≠ 0 then
    let after := arrayActualAfter file.prefixBytes ctx p f.typeId
    if nominalMasked file ctx mask p || after == 0 then none
    else some (arrayInput f.typeId (ArrayBindings.binding ctx.arrayNames (arrayTarget file.prefixBytes ctx p)) after)
  else match f.kind with
    | .boolean => (conds.read facts p).map fun r => r.original.input ExpressionActual.boolean
    | .integer => do
      let original ← ints.read p
      let bounds ← original.value.term.infer (checkAt (expressionActualOps (callerAt ctx)) original.value.entries bodies) (model facts)
      if bounds.isEmpty || !bounds.included f.bounds then none else some (original.input ExpressionActual.integer)

theorem readReachedInput_iff {file ctx mask facts model bodies ints conds f p v}
    (bounded : p ≤ file.prefixBytes.length + 1) :
    readReachedInput file ctx mask facts model bodies ints conds f p = some v ↔
      ReachedInputAt file ctx mask facts model bodies ints conds f p v := by
  constructor
  · intro found
    unfold readReachedInput at found
    split at found
    · contradiction
    · rename_i positive
      split at found
      · dsimp only at found
        split at found
        · contradiction
        · rename_i yes
          cases found
          simp only [Bool.or_eq_true, beq_iff_eq, not_or] at yes
          exact .array positive (Bool.eq_false_iff.mpr yes.1) (arrayActual_sound yes.2)
      · rename_i simple
        have scalar := Classical.not_not.mp simple
        split at found
        · rename_i kind
          obtain ⟨r, read, rfl⟩ := Option.map_eq_some_iff.mp found
          exact .boolean positive scalar kind ((conds.recognizes bounded).mp read)
        · rename_i kind
          obtain ⟨r, read, rest⟩ := Option.bind_eq_some_iff.mp found
          obtain ⟨bounds, checked, done⟩ := Option.bind_eq_some_iff.mp rest
          split at done
          · contradiction
          · rename_i yes
            cases done
            simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at yes
            exact .integer positive scalar kind ((ints.recognizes bounded).mp read) checked (Bool.eq_false_iff.mpr yes.1) yes.2
  · intro source
    cases source with
    | array positive visible original =>
      have extent := original.cursorBounds bounded
      simp [readReachedInput, positive, Nat.ne_of_gt original.nominal, original.complete, visible,
        Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) extent.1), ← original.resolved]
    | boolean positive scalar kind original =>
      simp only [readReachedInput, positive, scalar, ne_eq, not_true_eq_false, ↓reduceIte, kind,
        (conds.recognizes bounded).mpr original, Option.map_some]
    | integer positive scalar kind original checked nonempty included =>
      simp only [readReachedInput, positive, scalar, ne_eq, not_true_eq_false, ↓reduceIte, kind,
        (ints.recognizes bounded).mpr original, Bind.bind, Option.bind, checked, nonempty, included,
        Bool.not_true, Bool.false_or, Bool.false_eq_true]

def reachedInputs (file : OriginalFile) (ctx : ParseContext) (mask : NameSpan) (facts : ActiveFlow)
    (model : ActiveFlow → Flow) (bodies : Bodies) (ints : Grammar file.prefixBytes IntegerOperand)
    (conds : ConditionGrammar file.prefixBytes) : InputGrammar file.prefixBytes ReadExpression where
  read := readReachedInput file ctx mask facts model bodies ints conds
  At := ReachedInputAt file ctx mask facts model bodies ints conds
  recognizes := fun _ _ _ bounded => readReachedInput_iff bounded
  bounds := by
    intro f p v bounded source
    cases source with
    | array _ _ original => exact original.cursorBounds bounded
    | boolean _ _ _ original => exact conds.bounds bounded original
    | integer _ _ _ original _ _ _ => exact ints.bounds bounded original

/-- Both scalar argument branches are checked at the caller's reached flow.
The array-formal branch uses the same component range invariant as the native
body reader, supplied by the actual declaration or body frame. -/
theorem ReachedInputAt.checked {file ctx mask facts model bodies ints conds f p v}
    (source : ReachedInputAt file ctx mask facts model bodies ints conds f p v)
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (integers : ints.Original (callerAt ctx) ExpressionActual.integer)
    (conditions : conds.Valid ctx model bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (arrays : ctx.ArraysReady file.prefixBytes)
    (cells : ∀ item ∈ ctx.arrayNames, item.typeId ≠ 0 →
      NamedArrayParameters.componentIntervalsFit item.viewDescriptor (model facts).scalars = true) :
    PayloadFacts file (callerAt ctx) p v ∧ v.value.term.check (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) v.value.nested bodies) (model facts) (formalType f ctx.arrayTypes) = true := by
  cases source with
  | @array item after _ _ original =>
    have named := Nat.ne_of_gt original.nominal
    have fits := original.matches arrays
    have components := cells _ original.member (fun zero => named (original.sameType.symm.trans zero))
    refine ⟨PayloadFacts.atom rfl trivial, ?_⟩
    rw [formalType, ite_eq_left named]
    change (decide (((ArrayBindings.arrayType ctx.arrayTypes f.typeId).domain f.typeId).Matches f.typeId item.viewDescriptor) &&
      NamedArrayParameters.componentIntervalsFit item.viewDescriptor (model facts).scalars) = true
    simp [fits, components]
  | boolean _ scalar kind original =>
    have read := conditions start bound compatible within original
    exact ⟨read.source, by
      simp only [Parsed.input, formalType, scalar, ne_eq, not_true_eq_false, ↓reduceIte, kind, ExpressionActual.check,
        read.branches.checked, Option.isSome_some]⟩
  | integer _ scalar kind original found nonempty included =>
    exact ⟨integers start bound original, by
      simp only [Parsed.input, formalType, scalar, ne_eq, not_true_eq_false, ↓reduceIte, kind, ExpressionActual.check,
        found, Option.any_some, nonempty, included, Bool.not_false, Bool.true_and]⟩

theorem readReachedInput_body {file ctx mask facts bodies ints conds f p v}
    (read : readReachedInput file ctx mask facts (fun active => ctx.flow active) bodies ints conds f p = some v)
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (integers : ints.Original (callerAt ctx) ExpressionActual.integer)
    (conditions : conds.Valid ctx (fun active => ctx.flow active) bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (arrays : ctx.ArraysReady file.prefixBytes) (body : ctx.elaborating = false) :
    PayloadFacts file (callerAt ctx) p v ∧ v.value.term.check (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) v.value.nested bodies) (ctx.flow facts) (formalType f ctx.arrayTypes) = true :=
  ((readReachedInput_iff bound).mp read).checked start bound integers conditions compatible within arrays
    (fun _ member named => NamedArrayParameters.componentIntervalsFit_of_full (arrays.componentRanges body member named facts))

/-- Materialize one actual local or package call from the reached reader at
each original payload. A nested Boolean chain enters the resulting table
through its actual named or positional formal slot. -/
theorem reachedWrittenCall_original {file : OriginalFile} {ctx catalog mask facts bodies ints conds p kind call}
    (read : readWrittenCall file.text ctx catalog mask
      (readReachedInput file ctx mask facts (fun active => ctx.flow active) bodies ints conds) p kind = some call)
    (valid : file.Valid) (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (integers : ints.Original (callerAt ctx) ExpressionActual.integer)
    (conditions : conds.Valid ctx (fun active => ctx.flow active) bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (arrays : ctx.ArraysReady file.prefixBytes) (body : ctx.elaborating = false) :
    PayloadFacts file (callerAt ctx) p (call.asInput file p kind) := by
  let g := reachedInputs file ctx mask facts (fun active => ctx.flow active) bodies ints conds
  have source : WrittenCallAt file.text ctx catalog mask g p kind call := (readWrittenCall_iff bound).mp read
  apply source.materialize_in_unit start bound valid
  intro f pos input later limit original
  exact (readReachedInput_body ((g.recognizes f pos input limit).mpr original)
    (Nat.le_trans start (Nat.le_of_lt later)) limit integers conditions compatible within arrays body).1

end Silver.ScalarFunctions.Occurrence.Mixed
