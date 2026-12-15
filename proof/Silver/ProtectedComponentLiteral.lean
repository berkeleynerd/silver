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

/-- Each arm of the native Boolean return chooses a visibility flag and a
token. The same choices are rendered when checking the original helper. -/
structure LiteralArm where
  trueFlag : Bool
  trueToken : Bool

def LiteralArm.eval (arm : LiteralArm) (text : Source) (marks : HiddenMarks) (first after : Nat) : Bool :=
  !(if arm.trueFlag then marks.trueHidden else marks.falseHidden) &&
    decide (tokenAfter text first (.word (if arm.trueToken then "true" else "false")) = after)

def literalArms : LiteralArm × LiteralArm := (⟨true, true⟩, ⟨false, false⟩)

/-- The initializer reader already supplied the complete expression span. The
literal guard rejects hidden names and any match shorter than that span. -/
def componentLiteral (text : Source) (marks : HiddenMarks) (object : ObjectResult) : Bool :=
  let first := object.initFirst
  let after := object.initAfter
  if first = 0 ∨ text.length < first ∨ after ≤ first then false
  else if object.mark.kind = .boolean then
    literalArms.1.eval text marks first after || literalArms.2.eval text marks first after
  else decide ((ScalarLiteral.read text (magnitudeStart text first)).after = after)

/-- A predefined literal requires the corresponding inherited mark to be
clear and no bare binding of that spelling in any table at this declaration. -/
def LiteralAt (text : Source) (frame : ParserState) (object : ObjectResult) : Prop :=
  0 < object.initFirst ∧ object.initFirst ≤ text.length ∧ object.initFirst < object.initAfter ∧
    (if object.mark.kind = .boolean then
      (frame.hiding.trueHidden = false ∧ hiddenWord text frame "true" = false ∧
        tokenAfter text object.initFirst (.word "true") = object.initAfter) ∨
      (frame.hiding.falseHidden = false ∧ hiddenWord text frame "false" = false ∧
        tokenAfter text object.initFirst (.word "false") = object.initAfter)
     else ∃ value, ScalarLiteral.IntegerAt text (magnitudeStart text object.initFirst) value object.initAfter)

/-- The scope is the input frame of Package_Object_At. Each literal consumes
the full initializer, including the optional sign on an Integer magnitude. -/
theorem componentLiteral_iff (text : Source) (frame : ParserState) (object : ObjectResult) :
    componentLiteral text (hiddenOuter text frame) object = true ↔ LiteralAt text frame object := by
  unfold componentLiteral LiteralAt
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
    · simp only [literalArms, LiteralArm.eval, hiddenOuter, ↓reduceIte, Bool.false_eq_true,
        Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_true_eq, and_assoc]
    · simp only [decide_eq_true_eq]
      constructor
      · intro finish
        exact ⟨(ScalarLiteral.read text (magnitudeStart text object.initFirst)).value, ScalarLiteral.integer_iff_read (magnitudeStart_bound inside) |>.mpr
          ⟨by rw [← finish], by omega⟩⟩
      · rintro ⟨value, parsed⟩
        exact congrArg (·.after) (ScalarLiteral.read_complete parsed)

end Silver.Packages.ProtectedObjects.Specification
