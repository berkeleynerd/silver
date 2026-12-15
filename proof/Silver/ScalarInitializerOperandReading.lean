module

public import Silver.ScalarInitializerNativeObjectCalls
public import Silver.ScalarCallNativeInputMeaning

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.OperandReading
open Occurrence Occurrence.Mixed Predicate ScalarExpression.Native

/-- Index zero has no scalar binding. An operand which inferred an interval
therefore has the same static flag under native name lookup and the checked
declaration metadata, including when the array cells hold intervals. -/
private theorem existing_static (names : ScalarExpression.Environment) (e : Integer.Expr)
    {ranges : Integer.Ranges} (zero : ranges 0 = none) {result} (found : e.infer ranges = some result) :
    ScalarExpression.isStatic names e = e.isStatic (ScalarMetadata.staticness names) := by
  induction e generalizing result with
  | literal | snapshot | indexed => rfl
  | name i =>
    by_cases positive : 0 < i
    · by_cases bounded : i ≤ names.length
      · simp [ScalarExpression.isStatic, Integer.Expr.isStatic, ScalarMetadata.staticness, positive, bounded]
      · have outside : names.length ≤ i - 1 := by omega
        simp [ScalarExpression.isStatic, Integer.Expr.isStatic, ScalarMetadata.staticness, bounded,
          ScalarExpression.binding, List.getD_eq_getElem?_getD, List.getElem?_eq_none outside, ScalarExpression.emptyBinding]
    · have missing : i = 0 := by omega
      simp [missing, Integer.Expr.infer, zero] at found
  | positive value ih | parenthesized value ih => exact ih found
  | negative value ih | absolute value ih =>
    obtain ⟨_, parsed, _⟩ := Option.bind_eq_some_iff.mp found
    exact ih parsed
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr
  | divide left right ihl ihr | modulo left right ihl ihr | remainder left right ihl ihr =>
    obtain ⟨_, l, _, r, _⟩ := (by simpa only [Integer.Expr.infer, Option.bind_eq_some_iff] using found)
    simp only [ScalarExpression.isStatic, Integer.Expr.isStatic, ihl l, ihr r]

theorem mixed_static (names : ScalarExpression.Environment) (v : IntegerOperand)
    {checker : Checker} {flow : Flow} (zero : flow.scalars 0 = none) {bounds} (read : v.infer checker flow = some bounds) :
    v.sourceStatic names = v.isStatic (ScalarMetadata.staticness names) := by
  induction v generalizing bounds with
  | existing e => exact existing_static names e zero read
  | call | indexed => rfl
  | unary op e ih =>
    obtain ⟨_, child, _⟩ := Option.bind_eq_some_iff.mp read
    exact ih child
  | binary op left right ihl ihr =>
    obtain ⟨_, l, _, r, _⟩ := (by simpa only [IntegerOperand.infer, Option.bind_eq_some_iff] using read)
    simp only [IntegerOperand.sourceStatic, IntegerOperand.isStatic, ihl l, ihr r]

abbrev fields := NativeInteger.Operand.ofResult

/-- The declaration sees the reached Integer reader's cursor, bounds,
staticness and the validity observation of its original operand. -/
theorem integer {file : OriginalFile} (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (p : Nat) (bound : p ≤ file.prefixBytes.length + 1)
    (zero : (model facts).scalars 0 = none) :
    let g := (reachedSource file ctx catalog policy.mask model bodies lengths).integer policy.mode facts
    fields ((NativeInput.callsAt file ctx catalog policy facts model bodies lengths).integer p) =
      NativeInteger.Operand.fromSource (callerAt ctx) (checkInteger g (callerAt ctx) bodies p (model facts)) := by
  let family := reachedSource file ctx catalog policy.mask model bodies lengths
  let g := family.integer policy.mode facts
  let origin : ReadEffects.Context := ⟨ctx, catalog, policy.watch⟩
  change fields (integerResult origin bodies (model facts) (g.read p)) = _
  change _ = NativeInteger.Operand.fromSource (callerAt ctx) (checkInteger g (callerAt ctx) bodies p (model facts))
  cases parsed : g.read p with
  | none => simp only [checkInteger, parsed, Option.bind_eq_bind, Option.bind_none]; rfl
  | some v =>
    have source := (g.recognizes bound).mp parsed
    have positive := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (g.bounds bound source).1)
    have counted := ((reachedSource_unfold (file := file) (ctx := ctx) (catalog := catalog) (mask := policy.mask)
      (model := model) (bodies := bodies) (lengths := lengths)).1.integer policy.mode facts
      (Nat.zero_le _) bound source).2
    let check := checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies
    have ok : ¬ (v.after = 0 ∨ v.value.term.readCount > ScalarExpression.maxOperands) :=
      not_or.mpr ⟨positive, Nat.not_lt.mpr counted⟩
    simp only [integerResult, ok, ↓reduceIte, checkInteger, parsed, Option.bind_eq_bind, Option.bind_some]
    change fields (match v.value.term.infer check (model facts) with | none => _ | some _ => _) =
      NativeInteger.Operand.fromSource _ ((v.value.term.infer check (model facts)).bind _)
    cases inferred : v.value.term.infer check (model facts) with
    | none => rfl
    | some b =>
      change NativeInteger.Operand.mk v.after b (v.value.term.sourceStatic ctx.scalarNames)
          (DeclarationEffects.ofReads (ReadEffects.complete origin (.integer v.value.term) v.value.entries)) =
        NativeInteger.Operand.mk v.after b (v.value.term.isStatic (ScalarMetadata.staticness ctx.scalarNames))
          (DeclarationEffects.ofSource (.integer v.value.term) v.value.entries)
      rw [DeclarationEffects.complete, mixed_static ctx.scalarNames _ zero inferred]

/-- The condition and nested actuals determine both its cursor and its
validity observation, including calls inside short-circuited branches. -/
theorem boolean {file : OriginalFile} (ctx : ParseContext) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) (env : ReachedContext (file := file) ctx model bodies lengths)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (within : facts.path.Bounded)
    (p : Nat) (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let g := (reachedSource file ctx catalog policy.mask model bodies lengths).condition policy.mode
    let checked := checkBoolean (conditionOperand g facts) (callerAt ctx) bodies p (model facts)
    NativeBoolean.observed ((NativeInput.callsAt file ctx catalog policy facts model bodies lengths).boolean p) =
      (NativeBoolean.cursor checked, NativeBoolean.effects checked) := by
  let family := reachedSource file ctx catalog policy.mask model bodies lengths
  let g := family.condition policy.mode
  have valid : family.Valid ctx model bodies := reachedDepth_valid env _
  let origin : ReadEffects.Context := ⟨ctx, catalog, policy.watch⟩
  let result : Option ConditionReading → ConditionResult × ScalarReadEffects.ReadEffect
    | none => (invalidCondition facts, ScalarReadEffects.noReads)
    | some r => (r.result, ReadEffects.complete origin (.boolean r.original.value.term) r.original.value.entries)
  let checked := checkBoolean (conditionOperand g facts) (callerAt ctx) bodies p (model facts)
  change NativeBoolean.observed (result (g.read facts p)) = (NativeBoolean.cursor checked, NativeBoolean.effects checked)
  dsimp only [checked]
  cases found : g.read facts p with
  | none => simp only [checkBoolean, conditionOperand, found, Option.map_none, Option.bind_eq_bind, Option.bind_none]; rfl
  | some reading =>
    have branches := (valid.condition policy.mode start bound compatible within ((g.recognizes bound).mp found)).branches.checked
    simp only [checkBoolean, conditionOperand, found, Option.map_some, Option.bind_eq_bind, Option.bind_some, branches]
    change (reading.result.after, DeclarationEffects.ofReads (ReadEffects.complete origin (.boolean reading.original.value.term)
        reading.original.value.entries)) =
      (reading.original.after, DeclarationEffects.ofSource (.boolean reading.original.value.term) reading.original.value.entries)
    rw [DeclarationEffects.complete]
    rfl

end Silver.ScalarFunctions.Initializers.OperandReading
