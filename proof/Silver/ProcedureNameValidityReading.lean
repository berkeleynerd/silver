module

public import Silver.ProcedureNameQualified
public import Silver.ComposeBounds

@[expose] public section

namespace Silver.Predicate
open Compose

theorem ActualNameFreeCursor.validityOperation {text : Source}
    {position limit targetFirst targetAfter contextFirst packageFirst packageAfter : Nat} {hidden prefixHidden : Bool}
    (trace : ActualNameFreeCursor text limit targetFirst targetAfter position)
    (positionBound : position ≤ text.length + 1)
    (accepted : Names.operationAfter text position .validity hidden contextFirst packageFirst packageAfter prefixHidden ≠ 0)
    (finishBound : Names.operationAfter text position .validity hidden contextFirst packageFirst packageAfter prefixHidden ≤ limit) :
    ActualNameFreeCursor text limit targetFirst targetAfter (Names.operationAfter text position .validity hidden contextFirst packageFirst packageAfter prefixHidden) := by
  simp only [Names.operationAfter, reduceCtorEq, or_self, ↓reduceIte] at accepted finishBound ⊢
  split at accepted
  · contradiction
  · rename_i visible
    rw [ite_eq_right visible] at finishBound ⊢
    split at accepted
    · rename_i qualified
      rw [ite_eq_left qualified] at finishBound ⊢
      split at accepted
      · contradiction
      rename_i visiblePrefix
      rw [ite_eq_right visiblePrefix] at finishBound ⊢
      change fixedAfter text (fixedAfter text (fixedAfter text position "silver_arguments" true) "." false)
        "input_is_valid" true ≠ 0 at accepted
      change fixedAfter text (fixedAfter text (fixedAfter text position "silver_arguments" true) "." false)
        "input_is_valid" true ≤ limit at finishBound
      have dotPositive : fixedAfter text (fixedAfter text position "silver_arguments" true) "." false ≠ 0 := qualified
      have prefixPositive := Compose.Expressions.model_fixed_input_nonzero text _ "." false dotPositive
      obtain ⟨reference, reading, qualified, endEq⟩ := validityReference positionBound accepted
      have start : NameBoundary text position limit := .ofFixed positionBound prefixPositive (by decide)
      change ActualNameFreeCursor text limit targetFirst targetAfter
        (fixedAfter text (fixedAfter text (fixedAfter text position "silver_arguments" true) "." false)
          "input_is_valid" true)
      rw [← endEq] at finishBound ⊢
      exact ((trace start).reference reading positionBound finishBound).cursor
    · rename_i plain
      rw [ite_eq_right plain] at finishBound ⊢
      split at accepted
      · rename_i used
        rw [ite_eq_left used] at finishBound ⊢
        exact (trace (.ofFixed positionBound accepted (by decide))).fixedIdentifier (word := "input_is_valid") positionBound (by decide) accepted finishBound
      · contradiction

end Silver.Predicate
