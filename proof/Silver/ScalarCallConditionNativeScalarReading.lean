module

public import Silver.ScalarCallConditionNativeScalarFields
public import Silver.ScalarCallConditionNativeScalarTargets
public import Silver.ScalarCallConditionNativeRelationModel

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarReadEffects ScalarExpression.Native

private theorem rejected_inference (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (v : Parsed IntegerOperand) (advanced : v.after ≠ 0) (budget : v.value.term.readCount ≤ ScalarExpression.maxOperands)
    (missing : (integerResult origin bodies flow (some v)).after = 0) :
    v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow = none := by
  cases found : v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow with
  | none => rfl
  | some b =>
    rw [integerResult_read origin bodies flow v b advanced budget found] at missing
    exact False.elim (advanced missing)

private theorem failed_right {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (model : ActiveFlow → Flow) (bodies : Bodies) (facts : ActiveFlow) (op : Comparison) (left : Parsed IntegerOperand)
    {q : Nat} (bound : q ≤ text.length + 1)
    (counted : ∀ p v, g.At p v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    (missing : (integerResult origin bodies (model facts) (g.read q)).after = 0) :
    (g.read q).bind (scalarPair origin.names model bodies facts op left) = none := by
  cases parsed : g.read q with
  | none => rfl
  | some v =>
    have original := (g.recognizes bound).mp parsed
    have advanced := (g.bounds bound original).1
    rw [parsed] at missing
    have failed := rejected_inference origin bodies (model facts) v (by omega) (counted q v original) missing
    simp only [Option.bind_some, scalarPair, failed]
    cases left.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) left.value.entries bodies) (model facts) <;> rfl

private theorem failed_left {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (model : ActiveFlow → Flow) (bodies : Bodies) (facts : ActiveFlow) {p : Nat} (bound : p ≤ text.length + 1)
    (counted : ∀ q v, g.At q v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    (missing : (integerResult origin bodies (model facts) (g.read p)).after = 0) :
    localScalarComparison origin.names g model bodies facts p = none := by
  cases parsed : g.read p with
  | none => simp only [localScalarComparison, parsed, Option.bind_eq_bind, Option.bind_none]
  | some v =>
    have original := (g.recognizes bound).mp parsed
    have advanced := (g.bounds bound original).1
    rw [parsed] at missing
    have failed := rejected_inference origin bodies (model facts) v (by omega) (counted p v original) missing
    simp only [localScalarComparison, parsed, Option.bind_eq_bind, Option.bind_some]
    cases op : (comparisons text).read v.after with
    | none => rfl
    | some token =>
      rcases token with ⟨q, symbol⟩
      simp only [Option.bind_some]
      cases g.read q with
      | none => rfl
      | some r => simp only [Option.bind_some, scalarPair, failed, Option.bind_eq_bind, Option.bind_none]

/-- The Integer arm executes both readers in the same incoming flow. It can
reject at either operand or the comparison. On success the returned cursor,
both refined flows, and both read masks come from those original operands. -/
theorem scalar_relation_projection {file : OriginalFile} (ctx : Predicate.Native.Context) (cells : ArrayBindings.InitializerCells.Storage)
    (catalog : Visibility.Catalog) (policy : NativeInput.Policy) (facts : ActiveFlow) (model : ActiveFlow → Flow)
    (bodies : Bodies) (operands : ActiveFlow → Grammar file.prefixBytes IntegerOperand)
    (source : (operands facts).Original (callerAt ctx.model) ExpressionActual.integer)
    (counted : ∀ q v, (operands facts).At q v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    (targets : ∀ q v, q ≤ file.prefixBytes.length + 1 → (operands facts).At q v →
      bareTarget file.prefixBytes ctx.model q v.after = operandTarget ctx.model v.value.term)
    (helpers : Native.ScalarHelpers.Calls) (meaning : Native.ScalarHelpers.PrimitiveMeaning helpers)
    (definitions : Native.ScalarHelpers.DefinitionEquations helpers)
    (textValid : Compose.Expressions.ValidText file.prefixBytes) (contextValid : Native.ValidContext file.prefixBytes ctx)
    (flowValid : Native.ValidFlow ctx facts) (zero : (model facts).scalars 0 = none)
    (calls : RelationCalls) (boolean : Relation) {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (entry : p ≠ 0)
    (choice : calls.classify ⟨file.prefixBytes, ctx.model, cells, catalog, policy⟩ p = .integer)
    (length : (lengthAt file.prefixBytes ctx.model p false).after = 0)
    (integer : ∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 →
      calls.integer ⟨file.prefixBytes, ctx.model, cells, catalog, policy⟩ q facts =
        integerResult ⟨ctx.model, catalog, policy.watch⟩ bodies (model facts) ((operands facts).read q))
    (scalar : ∀ q l r op, q ≤ file.prefixBytes.length + 1 →
      calls.scalarCondition ⟨file.prefixBytes, ctx.model, cells, catalog, policy⟩ p q facts l r op =
        fromScalarCondition (Native.ScalarHelpers.fullScalarCondition helpers file.prefixBytes ctx p q facts l r op)) :
    let f : Frame := ⟨file.prefixBytes, ctx.model, cells, catalog, policy⟩
    relationBody.eval calls boolean f p facts = project ⟨ctx.model, catalog, policy.watch⟩ facts
      ((reachedScalar ctx.model operands model bodies).read facts p) := by
  let f : Frame := ⟨file.prefixBytes, ctx.model, cells, catalog, policy⟩
  let g := operands facts
  let origin : ReadEffects.Context := ⟨ctx.model, catalog, policy.watch⟩
  let read := fun q => integerResult origin bodies (model facts) (g.read q)
  change calls.classify f p = .integer at choice
  change (lengthAt f.text f.context p false).after = 0 at length
  change ∀ q, p ≤ q → q ≤ file.prefixBytes.length + 1 → calls.integer f q facts = read q at integer
  dsimp only
  rw [scalar_comparison_read ctx.model operands model bodies facts start bound source]
  change relationBody.eval calls boolean f p facts = project origin facts (localScalarComparison ctx.model g model bodies facts p)
  simp [relationBody, RelationBody.eval, entry, choice, length, ModelPosition.eval, integer p (Nat.le_refl _) bound]
  by_cases missing : (read p).after = 0
  · have stop := failed_left origin g model bodies facts bound counted missing
    rw [ite_eq_left missing]
    exact (congrArg (project origin facts) stop).symm
  · obtain ⟨left, a⟩ := scalar_reading g origin bodies (model facts) p bound zero missing
    have first := (g.recognizes bound).mpr a.source
    have leftBounds := g.bounds bound a.source
    let op := comparisonAt file.prefixBytes left.after
    have cursor : (read p).after = left.after := a.cursor
    rw [ite_eq_right missing, cursor]
    by_cases absent : op.after = 0
    · have noOp : (comparisons file.prefixBytes).read left.after = none := by
        rw [comparisons_eq, ite_eq_left absent]
      rw [ite_eq_left absent, ite_eq_left (show fullInvalid.after ≤ p from Nat.zero_le _)]
      simp only [localScalarComparison, first, noOp, Option.bind_eq_bind, Option.bind_some, Option.bind_none, project]
    · have token : (comparisons file.prefixBytes).read left.after = some (op.after, op.operator) := by
        rw [comparisons_eq, ite_eq_right absent]
      have step := (comparisons file.prefixBytes).bounds leftBounds.2 (((comparisons file.prefixBytes).recognizes leftBounds.2).mp token)
      have later : p < op.after := Nat.lt_trans leftBounds.1 step.1
      rw [ite_eq_right absent, integer op.after (Nat.le_of_lt later) step.2]
      simp only [localScalarComparison, first, token, Option.bind_eq_bind, Option.bind_some]
      by_cases bad : (read op.after).after = 0
      · rw [ite_eq_left (show (read op.after).after ≤ p from bad ▸ Nat.zero_le _),
          failed_right origin g model bodies facts op.operator left step.2 counted bad]
        rfl
      · obtain ⟨right, b⟩ := scalar_reading g origin bodies (model facts) op.after step.2 zero bad
        have rightBounds := g.bounds step.2 b.source
        have finish : p < (read op.after).after := b.cursor ▸ Nat.lt_trans later rightBounds.1
        rw [ite_eq_right (Nat.not_le.mpr finish), scalar op.after _ _ _ step.2,
          (g.recognizes step.2).mpr b.source, Option.bind_some]
        exact scalar_pair_fields ctx catalog policy.watch g model bodies helpers meaning definitions textValid contextValid
          facts flowValid bound step.2 op.operator a b (a.cursor ▸ targets p left bound a.source)
          (b.cursor ▸ targets op.after right step.2 b.source)

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
