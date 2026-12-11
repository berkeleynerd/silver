module

public import Silver.ScalarInitializerSingleArgumentTokens
public import Silver.ScalarInitializerMainChoices

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence

private theorem namesEmpty {text ctx p stop slot info}
    (name : TextNameAt text ctx p stop slot info) (empty : ctx.names = []) : False := by
  have found := name.typed
  simp only [Bindings.BindingEnvironment.get, empty, List.getElem?_nil, ite_self] at found
  contradiction

/-- None of the written atoms of an ordinary text initializer starts with the
identifier of either form of First_Or_Default in an empty text environment. -/
private theorem operation_not_text {text ctx g kind p stop value} (parsed : TextSyntax text ctx g kind p stop value)
    (empty : ctx.names = []) (bounded : p ≤ text.length + 1)
    (first : lowercase (Cursor.byteAt text (skipAt text p)) = 115 ∨
      lowercase (Cursor.byteAt text (skipAt text p)) = 102) : False := by
  induction parsed with
  | stringLiteral _ quote _ => rw [quote] at first; exact (by decide : ¬ (lowercase 34 = 115 ∨ lowercase 34 = 102)) first
  | characterLiteral literal => rw [literal.opening] at first; exact (by decide : ¬ (lowercase 39 = 115 ∨ lowercase 39 = 102)) first
  | stringName name _ _ | characterName name _ | slice name _ _ _ _ _ _ _ _ _ | element name _ _ _ _ _ _ =>
    exact namesEmpty name empty
  | image head _ _ =>
    have integer := head.typed.1
    rw [fixedAfter_skipped bounded] at integer
    have initial : lowercase (Cursor.byteAt text (skipAt text _)) = 105 := fixedHead bounded (by decide) integer
    omega
  | grouped opening _ _ _ =>
    have char := opening.2.2.1
    change Cursor.byteAt text (skipAt text _) = 40 at char
    rw [char] at first
    exact (by decide : ¬ (lowercase 40 = 115 ∨ lowercase 40 = 102)) first
  | concatenate _ _ _ left _ => exact left bounded first

theorem Acquisition.noString {file : OriginalFile} {s bytes arguments} (source : Acquisition file.prefixBytes s) (empty : s.names = [])
    {before ctx scope integers} : readTextObject file arguments s before ctx scope .string integers ≠ some bytes := by
  intro accepted
  have typed := readTextObject_iff.mp accepted
  have bound := TextKind.valueFirst_bound file.prefixBytes s .string
  have parsed := (textGrammar_original bound typed.parsed).source
  exact operation_not_text parsed (by simpa only [textObjectContext, initializationContext, contextOf, contextFor] using empty) bound source.valueHead

theorem Acquisition.noCharacter {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s) {before ctx scope integers} :
    readTextObject file arguments s before ctx scope .character integers ≠ some r := by
  intro accepted
  have typed := readTextObject_iff.mp accepted
  exact source.noCharacterHeader typed.accepted.1 rfl

theorem Acquisition.noBoolean {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s) {before ctx scope booleans} :
    readBooleanDeclaration file arguments s before ctx scope booleans ≠ some r := by
  intro accepted
  exact source.noBooleanHeader arguments (readBooleanDeclaration_iff.mp accepted).ready

theorem Acquisition.noInteger {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s)
    (empty : s.subtypeNames.items = []) {before ctx scope integers} :
    readIntegerDeclaration file arguments s before ctx scope integers ≠ some r := by
  intro accepted
  have original := readIntegerDeclaration_iff.mp accepted
  exact source.noIntegerHeader empty (IntegerHeader.constraint_source (original.header ▸ original.visible)).typeMark

theorem Acquisition.noArray {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s)
    (empty : s.arrayNames.types = []) {before ctx scope integers booleans} :
    readArrayDeclaration file arguments s before ctx scope integers booleans ≠ some r := by
  intro accepted
  obtain ⟨denyInt, denyBool⟩ := source.noArrayHeaders empty arguments
  have fail : readArrayDeclaration file arguments s before ctx scope integers booleans = none := by
    unfold readArrayDeclaration
    dsimp only
    rw [decide_eq_false denyBool, decide_eq_false denyInt]
    simp only [readArrayComponents, Bool.false_eq_true, ↓reduceIte, Option.map_none, ite_self]
  rw [fail] at accepted
  contradiction

theorem Acquisition.noObject {file : OriginalFile} {s arguments before ctx scope g}
    (source : Acquisition file.prefixBytes s) (names : s.names = []) (subtypes : s.subtypeNames.items = [])
    (arrays : s.arrayNames.types = []) (object : MainDispatch.ObjectAt file arguments s before ctx scope g) : False := by
  obtain ⟨object, selected⟩ := object
  cases object with
  | integer r => exact source.noInteger subtypes selected
  | boolean r => exact source.noBoolean selected
  | array r => exact source.noArray arrays selected
  | text k r =>
    cases k with
    | string => exact source.noString names selected
    | character => exact source.noCharacter selected

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
