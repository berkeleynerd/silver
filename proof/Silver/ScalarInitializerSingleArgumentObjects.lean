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

private theorem typePosition {text s} (source : Acquisition text s) :
    scalarDeclarationTypeFirst text s = skipAt text (declarationConstantAfter text s) := by
  exact congrArg (skipAt text) (ite_eq_left source.constant)

private theorem typeHead_other {text s} (source : Acquisition text s) (word : String) (length : 0 < word.toList.length)
    (different : (word.toList[0]'length).toNat ≠ 115) : fixedAfter text (declarationConstantAfter text s) word true = 0 := by
  apply Classical.byContradiction
  intro present
  exact different ((fixedHead (fixedAfter_result_bound text _ "constant" true (by decide)) length present).symm.trans source.typeHead)

private theorem typeAt_other {text s} (source : Acquisition text s) (word : String) (length : 0 < word.toList.length)
    (different : (word.toList[0]'length).toNat ≠ 115) : fixedAfter text (scalarDeclarationTypeFirst text s) word true = 0 := by
  have bound : declarationConstantAfter text s ≤ text.length + 1 := fixedAfter_result_bound text (declarationColonAfter text s) "constant" true (by decide)
  rw [typePosition source, fixedAfter_skipped bound]
  exact typeHead_other source word length different

private theorem characterTypePresent {text s args parts} (accepted : characterDeclarationRejected text s args parts = false) :
    parts.typeAfter ≠ 0 := by
  intro zero
  simp [characterDeclarationRejected, zero] at accepted

theorem Acquisition.noCharacter {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s) {before ctx scope integers} :
    readTextObject file arguments s before ctx scope .character integers ≠ some r := by
  intro accepted
  have typed := readTextObject_iff.mp accepted
  exact (characterTypePresent typed.accepted.1) (typeAt_other source "character" (by decide) (by decide))

private theorem booleanTypePresent {text s args parts} (accepted : booleanDeclarationReady text s args parts = true) :
    parts.typeAfter ≠ 0 := by
  simp only [booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at accepted
  exact accepted.2.1

theorem Acquisition.noBoolean {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s) {before ctx scope booleans} :
    readBooleanDeclaration file arguments s before ctx scope booleans ≠ some r := by
  intro accepted
  exact (booleanTypePresent (readBooleanDeclaration_iff.mp accepted).ready) (typeAt_other source "boolean" (by decide) (by decide))

private theorem bareFirst {text p} (r : QualifiedNames.Reference) (read : QualifiedNames.At text p r)
    (bare : r.qualifierFirst = 0) : r.first = skipAt text p := by
  cases read with
  | bare => rfl
  | qualified positive _ _ _ _ => exact False.elim ((Nat.ne_of_gt positive) bare)

private theorem builtinTypeFirst {text s p result} (typed : ScalarTypeAt text s p result)
    (empty : s.subtypeNames.items = []) : lowercase (Cursor.byteAt text (skipAt text p)) = 105 := by
  have absent (a b q r : Nat) : IntegerSubtypes.lookup text s.subtypeNames a b q r = 0 := by
    have bound := IntegerSubtypes.lookup_bound text s.subtypeNames a b q r
    rw [empty] at bound
    exact Nat.eq_zero_of_le_zero bound
  cases typed with
  | integer firstEq afterEq bare _ advances _ _ _ _ _ _ _ _ _ spelled =>
    have forward : (QualifiedNames.read text p).after ≠ 0 := by omega
    have first := firstEq.trans (bareFirst _ (QualifiedNames.read_sound text p forward) bare)
    have bytes := (Bool.and_eq_true_iff.mp spelled).2
    have head := of_decide_eq_true bytes ⟨0, by decide⟩
    rw [Nat.add_zero, first] at head
    exact head
  | named _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ found positive =>
    exact False.elim (positive (found.trans (absent ..)))
  | qualified _ _ _ _ found positive => exact False.elim (positive (found.trans (absent ..)))

theorem Acquisition.noInteger {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s)
    (empty : s.subtypeNames.items = []) {before ctx scope integers} :
    readIntegerDeclaration file arguments s before ctx scope integers ≠ some r := by
  intro accepted
  have original := readIntegerDeclaration_iff.mp accepted
  have typed := (IntegerHeader.constraint_source (original.header ▸ original.visible)).typeMark
  have builtin := builtinTypeFirst typed empty
  rw [typePosition source, skipAt_idempotent] at builtin
  have stringByte := source.typeHead
  omega

theorem Acquisition.noArray {file : OriginalFile} {s r arguments} (source : Acquisition file.prefixBytes s)
    (empty : s.arrayNames.types = []) {before ctx scope integers booleans} :
    readArrayDeclaration file arguments s before ctx scope integers booleans ≠ some r := by
  intro accepted
  let text := file.prefixBytes
  let parts := arrayDeclarationParts text s
  have noArray : parts.arrayAfter = 0 := by
    change fixedAfter text (if declarationConstantAfter text s ≠ 0 then declarationConstantAfter text s else declarationColonAfter text s) "array" true = 0
    rw [ite_eq_left source.constant]
    exact typeHead_other source "array" (by decide) (by decide)
  have emptyLookup (first after : Nat) : ArrayBindings.lookupType text s.arrayNames.types first after = 0 := by
    simp only [empty, ArrayBindings.lookupType, List.length_nil, ArrayBindings.lookupTypeFrom]
  have noNamed (p : Nat) : arrayTypeAt text s p = 0 := by
    simp only [arrayTypeAt, emptyLookup, ite_self]
  have noType : parts.typeId = 0 := noNamed _
  have denyInt : ¬ ArrayDeclarationReady text s arguments parts := fun h => h.2.2.1 ⟨noArray, noType⟩
  have denyBool : ¬ BooleanArrayDeclarationReady text s arguments parts := fun h => h.2.2.1 ⟨noArray, noType⟩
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
