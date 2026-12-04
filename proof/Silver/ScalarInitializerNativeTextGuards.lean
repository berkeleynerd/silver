module

public import Silver.ScalarInitializerNativeTextObjects
public import Silver.ComposeStringDeclarationEquation
public import Silver.ComposeModelCalls

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.NativeTextObjects
open Occurrence Occurrence.Mixed Predicate Compose Compose.Expressions

/-- Pass the full result of the selected expression reader to the
remaining declaration program. Its source arguments are supplied by
characterResult/stringResult before this binding. -/
def valueCalls (characterOperand : BindingValue) (stringOperand : TextResult) : Expressions.Calls :=
  {modelCalls with function := fun
    | .characterOperand => fun _ _ _ _ _ _ _ => characterOperand
    | .stringOperand => fun _ _ _ _ _ _ _ _ _ => stringOperand
    | fn => modelCalls.function fn}

private theorem gate {α : Type} {test : Bool} {allowed : Prop} [Decidable allowed] {bad good : α}
    (same : test = false ↔ allowed) : (if test then bad else good) = if allowed then good else bad := by
  by_cases permitted : allowed
  · simp [same.mpr permitted, permitted]
  · have rejected := Bool.eq_true_of_ne_false (fun passes => permitted (same.mp passes))
    simp [rejected, permitted]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem character_guard (text : Source) (s : ParserState) (arguments : Bool) (v : BindingValue) :
    StringNative.characterDeclarationBody.eval (valueCalls v invalidExpression.withNoReads) (Context.locals {text, state := s, arguments}) =
      finishCharacter text s arguments v := by
  rw [characterDeclaration_denotation]
  unfold characterDeclarationEquation finishCharacter
  apply gate
  dsimp +instances only [valueCalls, modelCalls, characterAllowed, characterDeclarationRejected, characterDeclarationParts,
    declarationFirst, declarationAfter, declarationConstantAfter, declarationColonAfter, spelling, isWord, ShellToken.word, ShellToken.symbol]
  simp only [decide_eq_true_eq, show s.arrayNames.table.items = s.arrayNames.names from rfl]
  by_cases fails : fixedAfter text v.after ";" false ≤ s.position
  · simp [fails, Nat.not_lt_of_ge fails]
  · have present : fixedAfter text v.after ";" false ≠ 0 := by omega
    simp [Bool.decide_or, Bool.or_assoc, fails, present, Nat.lt_of_not_ge fails]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem string_guard (text : Source) (s : ParserState) (arguments : Bool) (v : TextResult) :
    stringDeclarationBody.eval (lexical (valueCalls invalidValue.withNoReads v)) (Context.locals {text, state := s, arguments}) =
      finishString text s arguments v := by
  rw [stringDeclaration_denotation]
  unfold stringDeclarationEquation finishString
  apply gate
  dsimp +instances only [valueCalls, modelCalls, stringAllowed, declarationStringTypeHidden, fixedDeclarationBounds,
    declarationFirst, declarationAfter, declarationConstantAfter, declarationColonAfter, spelling, isWord, ShellToken.word, ShellToken.symbol]
  simp [Bool.or_eq_false_iff, Bool.and_eq_true, decide_eq_false_iff_not, Bool.decide_or, Bool.or_assoc,
    decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_false_imp]
  intros
  exact Decidable.imp_iff_not_or

/-- The physical functions return the native masks. Selecting the inherited
geometry view gives the same metadata for every full read effect, in both the
accepted and rejected cases. -/
theorem character_geometry (text : Source) (state : ParserState) (arguments : Bool) (v : BindingValue) :
    textDeclarationGeometry state (finishCharacter text state arguments v) =
      finishCharacter text state arguments v.toValueResult.withNoReads := by
  unfold finishCharacter store
  rw [apply_ite (textDeclarationGeometry state), textDeclarationGeometry_binding, textDeclarationGeometry_invalid] <;> rfl

theorem string_geometry (text : Source) (state : ParserState) (arguments : Bool) (v : TextResult) :
    textDeclarationGeometry state (finishString text state arguments v) =
      finishString text state arguments v.toExpressionResult.withNoReads := by
  unfold finishString store
  rw [apply_ite (textDeclarationGeometry state), textDeclarationGeometry_binding, textDeclarationGeometry_invalid] <;> rfl

end Silver.ScalarFunctions.Initializers.NativeTextObjects
