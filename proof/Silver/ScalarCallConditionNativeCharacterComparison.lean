module

public import Silver.ScalarCallConditionNativeCharacterReading
public import Silver.ScalarCallConditionNativeTextReading

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate ScalarReadEffects

private abbrev characters {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) :=
  NativeText.CharacterAtom.read text origin.names (fun q => integerResult origin bodies flow (g.read q))

private theorem comparison_cursor {text p q op} (bound : p ≤ List.length text + 1)
    (mark : (comparisons text).At p q op) : (comparisonAt text p).after = q := by
  have found := ((comparisons text).recognizes bound).mpr mark
  rw [comparisons_eq] at found
  dsimp only at found
  split at found
  · contradiction
  · exact congrArg Prod.fst (Option.some.inj found)

private theorem character_pair_result {file : OriginalFile} (origin : ReadEffects.Context)
    (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (flow : Flow) (facts : ActiveFlow)
    (names : NamesBoundsValid origin.names.names) (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    {p reading} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (pair : TextPairAt origin.names g .character bodies flow facts p reading) :
    characterBody.fromReader file.prefixBytes (characters origin g bodies flow) p facts = accepted origin facts.count reading := by
  cases pair with
  | @compared left next op selected right a b lhs mark pick rhs named fits _ =>
    change some (.character op : TextOperator) = some selected at pick
    cases Option.some.inj pick
    let grammar := textGrammar origin.names g .character
    have first := grammar.bounds bound lhs.source
    have middle := (comparisons file.prefixBytes).bounds first.2 mark
    have last := grammar.bounds middle.2 rhs.source
    obtain ⟨l, lm⟩ := checked_character_fields origin g bodies flow names integers start bound lhs.source lhs.count lhs.inferred
    obtain ⟨r, rm⟩ := checked_character_fields origin g bodies flow names integers
      (Nat.le_trans start (Nat.le_trans (Nat.le_of_lt first.1) (Nat.le_of_lt middle.1))) middle.2 rhs.source rhs.count rhs.inferred
    have notZero : left.after ≠ 0 := by omega
    have reached : next ≠ 0 := by omega
    have advanced : ¬ right.after ≤ p := by omega
    simp only [CharacterBody.fromReader, characterBody, ModelPosition.eval, characters, l.cursor,
      comparison_cursor first.2 mark, r.cursor, notZero, reached, advanced, l.nonliteral, r.nonliteral,
      named, Bool.not_true, Bool.false_eq_true, or_self, ↓reduceIte, model_union_reads, lm, rm,
      accepted, ConditionReading.result, Parsed.binary, textBranch]
    exact congrArg (fun rd => (⟨facts.count, ⟨right.after, facts, facts⟩, rd⟩ : Result))
      (effects_text_pair origin (.character op) left right facts facts).symm

private theorem native_character_pair {file : OriginalFile} (origin : ReadEffects.Context)
    (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (flow : Flow) (facts : ActiveFlow)
    (names : NamesBoundsValid origin.names.names) (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let read := characters origin g bodies flow
    let l := read p
    let op := comparisonAt file.prefixBytes l.after
    let r := read op.after
    l.after ≠ 0 → op.after ≠ 0 → p < r.after → (l.nonliteralSeen || r.nonliteralSeen) = true →
      ∃ result, TextPairAt origin.names g .character bodies flow facts p result := by
  dsimp only
  intro leftOk opOk rightOk named
  let read := characters origin g bodies flow
  let op := comparisonAt file.prefixBytes (read p).after
  obtain ⟨left, lhs, l, leftCount⟩ := positive_character_fields origin g bodies flow names integers start bound leftOk
  have first := (textGrammar origin.names g .character).bounds bound lhs.source
  have token : (comparisons file.prefixBytes).read left.after = some (op.after, op.operator) := by
    rw [comparisons_eq, ← lhs.cursor, ite_eq_right opOk]
  have mark := ((comparisons file.prefixBytes).recognizes first.2).mp token
  have second := (comparisons file.prefixBytes).bounds first.2 mark
  obtain ⟨right, rhs, r, rightCount⟩ := positive_character_fields origin g bodies flow names integers
    (Nat.le_trans start (Nat.le_trans (Nat.le_of_lt first.1) (Nat.le_of_lt second.1))) second.2 (Nat.ne_zero_of_lt rightOk)
  have oneLeft := original_character_length bound lhs.source names _ _ _ lhs.inferred
  have oneRight := original_character_length second.2 rhs.source names _ _ _ rhs.inferred
  refine ⟨_, .compared ⟨lhs.source, leftCount, lhs.inferred⟩ mark (selected := .character op.operator) rfl
    ⟨rhs.source, rightCount, rhs.inferred⟩ ?_ (decide_eq_true ⟨oneLeft, oneRight⟩) rfl⟩
  rw [← l.nonliteral, ← r.nonliteral]
  exact named

/-- The physical Character_Condition and the reached comparison agree on
both rejection and success, including the original call effects and flows. -/
theorem character_condition_projection {file : OriginalFile} (origin : ReadEffects.Context)
    (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (model : ActiveFlow → Flow) (facts : ActiveFlow)
    (names : NamesBoundsValid origin.names.names) (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (ordinary : origin.names.pure = false) :
    characterBody.fromReader file.prefixBytes (NativeText.CharacterAtom.read file.prefixBytes origin.names
      (fun q => integerResult origin bodies (model facts) (g.read q))) p facts =
        project origin facts (readTextCondition origin.names g .character p facts model bodies) := by
  let read := characters origin g bodies (model facts)
  let op := comparisonAt file.prefixBytes (read p).after
  have same := @text_pair_at_iff file origin.names g .character bodies model facts p start bound ordinary integers
  cases found : readTextCondition origin.names g .character p facts model bodies with
  | some v => exact character_pair_result origin g bodies (model facts) facts names integers start bound (same.mp found)
  | none =>
    change characterBody.fromReader file.prefixBytes read p facts = invalid facts
    simp only [CharacterBody.fromReader, characterBody, ModelPosition.eval]
    let r := if op.after = 0 then NativeText.ImageAtom.invalidAtom else read op.after
    by_cases bad : (read p).after = 0 ∨ op.after = 0 ∨ r.after ≤ p ∨ !((read p).nonliteralSeen || r.nonliteralSeen)
    · exact ite_eq_left bad
    · have first : (read p).after ≠ 0 := fun h => bad (Or.inl h)
      have token : op.after ≠ 0 := fun h => bad (Or.inr (Or.inl h))
      dsimp only [r] at bad
      rw [ite_eq_right token] at bad
      have last : p < (read op.after).after := Nat.lt_of_not_ge (fun h => bad (Or.inr (Or.inr (Or.inl h))))
      have named : ((read p).nonliteralSeen || (read op.after).nonliteralSeen) = true := by
        cases both : ((read p).nonliteralSeen || (read op.after).nonliteralSeen) with
        | false => exact False.elim (bad (Or.inr (Or.inr (Or.inr (by rw [both]; rfl)))))
        | true => rfl
      obtain ⟨v, original⟩ := native_character_pair origin g bodies (model facts) facts names integers start bound first token last named
      have succeeded := same.mpr original
      rw [found] at succeeded
      contradiction

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
