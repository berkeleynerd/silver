module

public import Silver.ApplicationPackageDeclarationsTypes
public import Silver.ScalarLiteral

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose ApplicationPackageDeclarations

/-- The optional sign belongs to the initializer expression. Read_Integer starts
at the magnitude, after the trivia following that sign. -/
def magnitudeStart (text : Source) (first : Nat) : Nat :=
  let byte := Cursor.byteAt text first
  if byte = 43 ∨ byte = 45 then skipAt text (first + 1) else first

theorem magnitudeStart_bound {text : Source} {first : Nat} (inside : first ≤ text.length) :
    magnitudeStart text first ≤ text.length + 1 := by
  dsimp only [magnitudeStart]
  split
  · simpa [skipAt] using (Cursor.triviaPosition_bounds text (first + 1) (by omega) (by omega)).2
  · omega

/-- The initializer reader already supplied the complete expression span. The
literal guard rejects a shorter match, including a literal followed by an operator. -/
def componentLiteral (text : Source) (object : ObjectResult) : Bool :=
  let first := object.initFirst
  let after := object.initAfter
  if first = 0 ∨ text.length < first ∨ after ≤ first then false
  else if object.mark.kind = .boolean then
    decide (tokenAfter text first (.word "true") = after ∨ tokenAfter text first (.word "false") = after)
  else decide ((ScalarLiteral.read text (magnitudeStart text first)).after = after)

/-- The token reader and integer grammar consume exactly the same final byte
position as the object initializer, including in based or exponent notation. -/
theorem componentLiteral_iff (text : Source) (object : ObjectResult) :
    componentLiteral text object = true ↔
      0 < object.initFirst ∧ object.initFirst ≤ text.length ∧ object.initFirst < object.initAfter ∧
      (if object.mark.kind = .boolean then
        tokenAfter text object.initFirst (.word "true") = object.initAfter ∨
          tokenAfter text object.initFirst (.word "false") = object.initAfter
       else ∃ value, ScalarLiteral.IntegerAt text (magnitudeStart text object.initFirst) value object.initAfter) := by
  unfold componentLiteral
  by_cases span : object.initFirst = 0 ∨ text.length < object.initFirst ∨ object.initAfter ≤ object.initFirst
  · simp only [span, ↓reduceIte]
    constructor
    · intro impossible
      contradiction
    · rintro ⟨_, _, _, _⟩
      omega
  · simp only [span, ↓reduceIte]
    have first : 0 < object.initFirst := by omega
    have inside : object.initFirst ≤ text.length := by omega
    have progress : object.initFirst < object.initAfter := by omega
    simp only [first, inside, progress, true_and]
    split
    · simp
    · simp only [decide_eq_true_eq]
      constructor
      · intro finish
        exact ⟨(ScalarLiteral.read text (magnitudeStart text object.initFirst)).value, ScalarLiteral.integer_iff_read (magnitudeStart_bound inside) |>.mpr
          ⟨by rw [← finish], by omega⟩⟩
      · rintro ⟨value, parsed⟩
        exact congrArg (·.after) (ScalarLiteral.read_complete parsed)

end Silver.Packages.ProtectedObjects.Specification
