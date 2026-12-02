module

public import Silver.ScalarCallConditionNativeTextBudget

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate

/-- A physical text reader sees the call table of its own operand. -/
structure TextOperandAt (ctx : ParseContext) (g : Grammar text IntegerOperand) (kind : TextKind)
    (bodies : Bodies) (flow : Flow) (p : Nat) (v : Parsed TextReading) (length : LengthSummary) : Prop where
  source : (textGrammar ctx g kind).At p v
  count : textOperandCount v.value.term.term ≤ maxExpressionOperands
  inferred : v.value.term.term.inferLength (TextNames.ofBindings ctx.names) (callerAt ctx)
    (checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies) flow = some length

/-- Each operand retains its own original cursor, count and length. The
comparison result carries their joined call table and both outgoing flows. -/
inductive TextPairAt (ctx : ParseContext) (g : Grammar text IntegerOperand) (kind : TextKind)
    (bodies : Bodies) (flow : Flow) (facts : ActiveFlow) (p : Nat) : ConditionReading → Prop where
  | compared {left next op selected right a b} :
    TextOperandAt ctx g kind bodies flow p left a →
    (comparisons text).At left.after next op → textOperator kind op = some selected →
    TextOperandAt ctx g kind bodies flow next right b →
    (left.value.term.term.nonliteral || right.value.term.term.nonliteral) = true →
    selected.accepts facts.path a b = true →
    StringPrefixes.pair ctx.elaborating kind
      ⟨selected, TextNames.ofBindings ctx.names, left.value.term.term, right.value.term.term⟩ (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) (left.value.entries ++ right.value.entries) bodies) flow = true →
    TextPairAt ctx g kind bodies flow facts p
      ⟨left.binary (textComparison (TextNames.ofBindings ctx.names) selected) right,
        textBranch facts selected a b true, textBranch facts selected a b false⟩

theorem text_pair_at_iff {file : OriginalFile} (ctx : ParseContext) (g : Grammar file.prefixBytes IntegerOperand)
    (kind : TextKind) (bodies : Bodies) (model : ActiveFlow → Flow) (facts : ActiveFlow) {p : Nat}
    (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (ordinary : ctx.pure = false)
    (source : g.Original (callerAt ctx) ExpressionActual.integer) {reading : ConditionReading} :
    readTextCondition ctx g kind p facts model bodies = some reading ↔
      TextPairAt ctx g kind bodies (model facts) facts p reading := by
  rw [readTextCondition_iff bound]
  constructor
  · rcases reading with ⟨parsed, yes, no⟩
    rintro ⟨_, original, rel, a, b, term, l, r, allowed, t, f⟩
    cases original with
    | @compared left next op selected right lhs token pick rhs named =>
      change BooleanOperand.textCompare _ = .textCompare rel at term
      cases term
      obtain ⟨base, prefixes⟩ := Bool.and_eq_true_iff.mp allowed
      obtain ⟨counts, fits⟩ := Bool.and_eq_true_iff.mp base
      obtain ⟨lc, rc⟩ := of_decide_eq_true counts
      have span := (textGrammar ctx g kind).bounds bound lhs
      have step := (comparisons file.prefixBytes).bounds span.2 token
      obtain ⟨aTables, bTables⟩ := text_pair_lengths ctx g bodies (model facts) start bound step.2
        (Nat.le_of_lt step.1) source lhs rhs
      dsimp only at t f
      subst yes
      subst no
      exact .compared ⟨lhs, lc, aTables.trans l⟩ token pick ⟨rhs, rc, bTables.trans r⟩ named fits prefixes
  · rintro ⟨lhs, token, pick, rhs, named, fits, prefixes⟩
    have span := (textGrammar ctx g kind).bounds bound lhs.source
    have step := (comparisons file.prefixBytes).bounds span.2 token
    obtain ⟨aTables, bTables⟩ := text_pair_lengths ctx g bodies (model facts) start bound step.2
      (Nat.le_of_lt step.1) source lhs.source rhs.source
    refine ⟨ordinary, .compared lhs.source token pick rhs.source named, _, _, _, rfl,
      aTables.symm.trans lhs.inferred, bTables.symm.trans rhs.inferred, ?_, rfl, rfl⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨lhs.count, rhs.count⟩, fits⟩, prefixes⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
