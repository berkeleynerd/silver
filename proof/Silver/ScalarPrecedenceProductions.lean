module

public import Silver.ScalarPrecedenceSyntax

@[expose] public section

namespace Silver.ScalarExpression.Precedence

theorem symbol_absent {text position byte} :
    symbol text position byte = 0 ↔ ¬ ∃ finish, SymbolAt text position byte finish := by
  constructor
  · rintro absent ⟨_, token⟩
    have found := symbolAt_iff.mp token
    omega
  · intro absent
    exact Classical.byContradiction fun present => absent ⟨_, symbolAt_iff.mpr ⟨rfl, present⟩⟩

theorem wordAfter_absent {text position word} :
    wordAfter text position word = 0 ↔ ¬ ∃ after, WordAt text position word after := by
  constructor
  · rintro absent ⟨_, token⟩
    have bound := token.bounds
    have same := token.complete
    omega
  · intro absent
    exact Classical.byContradiction fun present => absent ⟨_, wordAfter_sound present⟩

/-- The atom interpretation chooses ordinary names, an array component, or an
attribute on its own domain. A group always contains a complete expression. -/
inductive PrimaryAt (text : Source) (Atom Group : Nat → Parsed → Prop) : Nat → Parsed → Prop
  | atom {position value} : (¬ ∃ after, SymbolAt text position 40 after) → Atom position value →
      PrimaryAt text Atom Group position value
  | grouped {position opened value closed} : SymbolAt text position 40 opened → Group opened value →
      SymbolAt text value.after 41 closed →
      PrimaryAt text Atom Group position ⟨closed, .parenthesized value.expression⟩

inductive FactorAt (text : Source) (Primary : Nat → Parsed → Prop) : Nat → Parsed → Prop
  | primary {position value} : (¬ ∃ after, WordAt text (skip text position) ("abs".toList.map Char.toNat) after) →
      Primary position value → FactorAt text Primary position value
  | absolute {position after value} : WordAt text (skip text position) ("abs".toList.map Char.toNat) after →
      Primary after value → FactorAt text Primary position ⟨value.after, .absolute value.expression⟩

inductive TermAt (text : Source) (Primary : Nat → Parsed → Prop) : Nat → Parsed → Prop
  | term {position head result} : FactorAt text Primary position head →
      TailAt text .multiplying (FactorAt text Primary) head result → TermAt text Primary position result

def DirectMinimumAt (text : Source) (position : Nat) : Prop :=
  ∃ finish, ScalarLiteral.IntegerAt text position ScalarLiteral.maxMagnitude finish ∧
    ¬ ∃ after, TokenAt text (skip text finish) .multiplying after

inductive SignedTermAt (text : Source) (Primary : Nat → Parsed → Prop) : Bool → Nat → Parsed → Prop
  | ordinary {allowSign position value} : skip text position ≠ 0 → skip text position ≤ text.length →
      ¬ AtLevel text (skip text position) .adding →
      TermAt text Primary (skip text position) value → SignedTermAt text Primary allowSign position value
  | minimum {position finish} : skip text position ≠ 0 → skip text position ≤ text.length →
      Cursor.byteAt text (skip text position) = 45 →
      ScalarLiteral.IntegerAt text (skip text (skip text position + 1)) ScalarLiteral.maxMagnitude finish →
      (¬ ∃ after, TokenAt text (skip text finish) .multiplying after) →
      SignedTermAt text Primary true position ⟨finish, .literal (signedValue ScalarLiteral.maxMagnitude true)⟩
  | signed {position value} : skip text position ≠ 0 → skip text position ≤ text.length →
      AtLevel text (skip text position) .adding →
      ¬ (Cursor.byteAt text (skip text position) = 45 ∧ DirectMinimumAt text (skip text (skip text position + 1))) →
      TermAt text Primary (skip text (skip text position + 1)) value →
      SignedTermAt text Primary true position (unary value (Cursor.byteAt text (skip text position) == 45))

inductive ExpressionAt (text : Source) (Primary : Nat → Parsed → Prop) : Bool → Nat → Parsed → Prop
  | expression {allowSign position head result} : SignedTermAt text Primary allowSign position head →
      TailAt text .adding (TermAt text Primary) head result → ExpressionAt text Primary allowSign position result

end Silver.ScalarExpression.Precedence
