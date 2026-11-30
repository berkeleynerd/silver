module

public import Silver.ScalarCallMixedInteger

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open ScalarExpression (skip skip_bounds)
open ScalarExpression.Precedence (AtLevel TokenAt operatorAfter)

def minimumAt (text : Source) (first finish : Nat) : Prop :=
  Cursor.byteAt text first = 45 ∧
    ScalarLiteral.IntegerAt text (skip text (first + 1)) ScalarLiteral.maxMagnitude finish ∧
    ¬ ∃ after, TokenAt text (skip text finish) .multiplying after

def directMinimum (text : Source) (first : Nat) : Option Nat :=
  let number := ScalarLiteral.read text (skip text (first + 1))
  if Cursor.byteAt text first = 45 ∧ number.after ≠ 0 ∧ number.value = ScalarLiteral.maxMagnitude ∧
      operatorAfter text (skip text number.after) .multiplying = 0 then some number.after else none

theorem directMinimum_iff {text : Source} {first finish} (within : first ≤ text.length) :
    directMinimum text first = some finish ↔ minimumAt text first finish := by
  have start := skip_bounds text (first + 1) (by omega)
  constructor
  · intro read
    unfold directMinimum at read
    dsimp only at read
    split at read
    · rename_i found
      cases read
      obtain ⟨minus, present, maximum, stopped⟩ := found
      have literal := ScalarLiteral.read_sound start.2 present
      rw [maximum] at literal
      exact ⟨minus, literal, ScalarExpression.Precedence.operatorAfter_absent.mp stopped⟩
    · contradiction
  · rintro ⟨minus, number, stopped⟩
    have extent := ScalarLiteral.integer_bounds number
    simp only [directMinimum, ScalarLiteral.read_complete number, minus, show finish ≠ 0 by omega,
      ScalarExpression.Precedence.operatorAfter_absent.mpr stopped, ne_eq, not_false_eq_true, and_self, ↓reduceIte]

theorem directMinimum_absent {text : Source} {first} (within : first ≤ text.length) :
    directMinimum text first = none ↔ ¬ ∃ finish, minimumAt text first finish := by
  constructor
  · rintro absent ⟨_, source⟩
    rw [(directMinimum_iff within).mpr source] at absent
    contradiction
  · intro absent
    cases equation : directMinimum text first with
    | none => rfl
    | some finish => exact False.elim (absent ⟨_, (directMinimum_iff within).mp equation⟩)

def minimum (finish : Nat) : Parsed IntegerOperand :=
  ⟨finish, ⟨.existing (.literal (ScalarExpression.signedValue ScalarLiteral.maxMagnitude true)), []⟩⟩

def signOperator (text : Source) (first : Nat) : UnaryOperator :=
  if Cursor.byteAt text first = 45 then .negative else .positive

inductive SignedAt {text : Source} (term : Grammar text IntegerOperand) (p : Nat) : Bool → Parsed IntegerOperand → Prop
  | ordinary {sign v} : skip text p ≠ 0 → skip text p ≤ text.length → ¬ AtLevel text (skip text p) .adding →
      term.At (skip text p) v → SignedAt term p sign v
  | minimum {finish} : skip text p ≠ 0 → skip text p ≤ text.length → minimumAt text (skip text p) finish →
      SignedAt term p true (minimum finish)
  | signed {v} : skip text p ≠ 0 → skip text p ≤ text.length → AtLevel text (skip text p) .adding →
      (¬ ∃ finish, minimumAt text (skip text p) finish) → term.At (skip text (skip text p + 1)) v →
      SignedAt term p true (v.unary (.unary (signOperator text (skip text p))) v.after)

def signedTerms {text : Source} (term : Grammar text IntegerOperand) (allowSign : Bool) : Grammar text IntegerOperand where
  read := fun p =>
    let first := skip text p
    if first = 0 ∨ first > text.length then none
    else if ¬ AtLevel text first .adding then term.read first
    else if !allowSign then none
    else match directMinimum text first with
      | some finish => some (minimum finish)
      | none => (term.read (skip text (first + 1))).map (fun v => v.unary (.unary (signOperator text first)) v.after)
  At := fun p => SignedAt term p allowSign
  recognizes := by
    intro p v bounded
    have trivia := skip_bounds text p bounded
    dsimp only
    constructor
    · intro found
      split at found
      · contradiction
      · rename_i valid
        split at found
        · exact .ordinary (by omega) (by omega) (by assumption) ((term.recognizes trivia.2).mp found)
        · split at found
          · contradiction
          · rename_i permitted
            have allow : allowSign = true := by cases allowSign <;> simp_all
            subst allowSign
            split at found
            · rename_i finish parsed
              cases found
              exact .minimum (by omega) (by omega) ((directMinimum_iff (by omega)).mp parsed)
            · rename_i absent
              obtain ⟨inner, original, rfl⟩ := Option.map_eq_some_iff.mp found
              have start := skip_bounds text (skip text p + 1) (by omega)
              exact .signed (by omega) (by omega) (Classical.not_not.mp (by assumption))
                ((directMinimum_absent (by omega)).mp absent) ((term.recognizes start.2).mp original)
    · intro source
      cases source with
      | ordinary nz within noSign source =>
        simp only [show ¬ (skip text p = 0 ∨ skip text p > text.length) by omega, ↓reduceIte,
          noSign, not_false_eq_true, (term.recognizes trivia.2).mpr source]
      | minimum nz within literal =>
        have sign : AtLevel text (skip text p) .adding := Or.inr literal.1
        simp only [show ¬ (skip text p = 0 ∨ skip text p > text.length) by omega, ↓reduceIte, sign,
          not_true_eq_false, Bool.not_true, Bool.false_eq_true, (directMinimum_iff within).mpr literal]
      | signed nz within sign absent source =>
        have start := skip_bounds text (skip text p + 1) (by omega)
        simp only [show ¬ (skip text p = 0 ∨ skip text p > text.length) by omega, ↓reduceIte, sign,
          not_true_eq_false, Bool.not_true, Bool.false_eq_true, (directMinimum_absent within).mpr absent,
          (term.recognizes start.2).mpr source, Option.map_some]
  bounds := by
    intro p v bounded source
    have trivia := skip_bounds text p bounded
    cases source with
    | ordinary _ _ _ original =>
      have extent := term.bounds trivia.2 original
      exact ⟨Nat.lt_of_le_of_lt trivia.1 extent.1, extent.2⟩
    | minimum _ within literal =>
      have start := skip_bounds text (skip text p + 1) (by omega)
      have extent := ScalarLiteral.integer_bounds literal.2.1
      exact ⟨by dsimp only [minimum]; omega, extent.2.1⟩
    | signed _ within _ _ original =>
      have start := skip_bounds text (skip text p + 1) (by omega)
      have extent := term.bounds start.2 original
      exact ⟨by dsimp only [Parsed.unary]; omega, extent.2⟩

theorem signedTerms_original {file : OriginalFile} {caller} {term : Grammar file.prefixBytes IntegerOperand}
    (source : term.Original caller ExpressionActual.integer) (allowSign : Bool) :
    (signedTerms term allowSign).Original caller ExpressionActual.integer := by
  intro p v started bounded written
  have trivia := skip_bounds file.prefixBytes p bounded
  cases written with
  | ordinary _ _ _ parsed =>
    have fact := source (by omega) trivia.2 parsed
    exact unary_facts (make := id) fact trivia.1 (Nat.le_refl _) (fun h => h) (fun _ h => h)
  | minimum => exact PayloadFacts.atom rfl trivial
  | signed _ within _ _ parsed =>
    have start := skip_bounds file.prefixBytes (skip file.prefixBytes p + 1) (by omega)
    have child := source (by omega) start.2 parsed
    exact unary_facts child (by omega) (Nat.le_refl _) (fun _ => trivial) (fun _ h => h)

def integers {text : Source} (primary : Grammar text IntegerOperand) (allowSign : Bool) : Grammar text IntegerOperand :=
  chain (integerOperators text .adding) (signedTerms (terms primary) allowSign) (terms primary) IntegerOperand.binary

theorem integers_original {file : OriginalFile} {caller} {primary : Grammar file.prefixBytes IntegerOperand}
    (leaves : primary.Original caller ExpressionActual.integer) (allowSign : Bool) :
    (integers primary allowSign).Original caller ExpressionActual.integer :=
  integer_chain_original (signedTerms_original (terms_original leaves) _) (terms_original leaves)

end Silver.ScalarFunctions.Occurrence.Mixed
