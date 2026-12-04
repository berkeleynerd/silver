module

public import Silver.ScalarPrecedenceSyntax

@[expose] public section

namespace Silver.ScalarExpression.Precedence

/-- Level-specific dispatch of the native Binary_After body. Its model reads
one complete word or symbol and leaves comparison and exponent tokens alone. -/
def levelTokenEnd (text : Source) (p : Nat) (level : Level) : Nat :=
  if p = 0 ∨ p > text.length then 0
  else if level = .adding then
    if Cursor.byteAt text p = 43 ∨ Cursor.byteAt text p = 45 then p + 1 else 0
  else if Cursor.byteAt text p = 42 then
    if p < text.length ∧ Cursor.byteAt text (p + 1) = 42 then 0 else p + 1
  else if Cursor.byteAt text p = 47 then
    if p < text.length ∧ Cursor.byteAt text (p + 1) = 61 then 0 else p + 1
  else
    let after := nameAfter text p
    if after ≠ 0 ∧ (Named.nameIs text p after ("mod".toList.map Char.toNat) ∨
        Named.nameIs text p after ("rem".toList.map Char.toNat)) then after else 0

theorem levelTokenEnd_eq (text : Source) (p : Nat) (level : Level) :
    levelTokenEnd text p level = operatorAfter text p level := by
  by_cases bad : p = 0 ∨ p > text.length
  · simp [levelTokenEnd, bad, operatorAfter, binaryAfter]
  · have positive : p ≠ 0 := fun zero => bad (Or.inl zero)
    cases level with
    | adding =>
      by_cases sign : Cursor.byteAt text p = 43 ∨ Cursor.byteAt text p = 45
      · rcases sign with plus | minus <;> simp [levelTokenEnd, operatorAfter, AtLevel, binaryAfter, *]
      · simp [levelTokenEnd, operatorAfter, AtLevel, bad, sign]
    | multiplying =>
      by_cases sign : Cursor.byteAt text p = 43 ∨ Cursor.byteAt text p = 45
      · rcases sign with plus | minus <;>
          simp [levelTokenEnd, operatorAfter, AtLevel, *, nameAfter, Named.identifierEnd, Named.letter]
      · by_cases times : Cursor.byteAt text p = 42
        · by_cases exponent : p < text.length ∧ Cursor.byteAt text (p + 1) = 42 <;>
            simp [levelTokenEnd, operatorAfter, AtLevel, binaryAfter, bad, times, exponent]
        · simp [levelTokenEnd, operatorAfter, AtLevel, binaryAfter, bad, sign, times]

end Silver.ScalarExpression.Precedence
