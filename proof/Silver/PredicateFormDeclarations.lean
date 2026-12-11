module

public import Silver.ScalarInitializerSingleArgumentTokens

@[expose] public section

namespace Silver.Predicate
open Compose
open ScalarFunctions.Initializers.MainPhysical.Single

private theorem acquisition_no_text {text s expression result integers hidden arrayTable values elaborating contextFirst}
    (source : Acquisition text s) (names : s.names = [])
    (parsed : Compose.ExpressionAt text s.names (declarationValuePosition text s) expression result
      integers hidden arrayTable values elaborating contextFirst) : False := by
  let p := declarationValuePosition text s
  have bounded : p ≤ text.length + 1 := fixedAfter_result_bound text _ ":=" false (by decide)
  have head := source.valueHead
  have noWord (word : String) (nonempty : 0 < word.toList.length)
      (different : (word.toList[0]'nonempty).toNat ≠ 115 ∧ (word.toList[0]'nonempty).toNat ≠ 102)
      (isWord : Bool) : fixedAfter text p word isWord = 0 := by
    apply Classical.byContradiction
    intro present
    have first := fixedHead bounded nonempty present
    exact head.elim (fun h => different.1 (first.symm.trans h)) (fun h => different.2 (first.symm.trans h))
  have missing (first after : Nat) : lookupName text s.names first after = 0 := by
    simp [names, lookupName, lookupFrom, lookupList]
  have noAtom {operand raw} (atom : ValueAt text s.names p operand raw
      integers hidden arrayTable values elaborating contextFirst) : False := by
    cases atom with
    | literal _ _ quote _ =>
      change lowercase (Cursor.byteAt text (skipAt text p)) = 115 ∨
        lowercase (Cursor.byteAt text (skipAt text p)) = 102 at head
      rw [quote] at head
      exact (by decide : ¬ (lowercase 34 = 115 ∨ lowercase 34 = 102)) head
    | reference _ _ found positive _ _ _ _ => exact positive (found.symm.trans (missing ..))
    | slice _ hasSlice _ => exact hasSlice.1 (missing ..)
    | image _ _ _ image =>
      have absent := noWord "integer" (by decide) (by decide) true
      apply image.typePresent
      simpa only [imageParts, fixedAfter_skipped bounded] using absent
  have noEmission {atoms} (emission : EmissionAt text s.names ({position := p} : ExpressionState) atoms
      integers hidden arrayTable values elaborating contextFirst) : False := by
    have firstAtom : ({position := p} : ExpressionState).needOperand = true ∧ fixedAfter text p "(" false = 0 :=
      ⟨rfl, noWord "(" (by decide) (by decide) false⟩
    rw [EmissionAt, ite_eq_left firstAtom] at emission
    obtain ⟨_, atom, _⟩ := emission
    exact noAtom atom
  cases parsed with
  | done _ complete => contradiction
  | last _ _ _ _ emitted | next _ _ _ _ _ emitted _ => exact noEmission emitted

/-- The argument acquisition is the first declaration in its shell. At that
original cursor an ordinary declaration region can neither stop at `begin`
nor read a declaration of any of its admitted kinds. -/
theorem acquisition_no_declarations {text s arguments declarations final}
    (source : Acquisition text s) (bounded : s.position ≤ text.length + 1)
    (names : s.names = []) (subtypes : s.subtypeNames.items = []) (arrays : s.arrayNames.types = [])
    (ordinary : DeclarationsAt text arguments s declarations final) : False := by
  cases ordinary with
  | done _ begins => exact begins (source.noKeyword bounded "begin" (by decide) (by decide))
  | callable _ _ present _ =>
    apply present
    apply (callableDeclarationAt_zero_iff ..).mpr
    constructor
    · unfold functionDeclarationAt
      rw [ite_eq_left (Or.inl (source.noKeyword bounded "function" (by decide) (by decide)))]
      rfl
    · have denied : procedureHeaderRejected text s arguments :=
        Or.inl (source.noKeyword bounded "procedure" (by decide) (by decide))
      rw [procedureDeclarationAt, ite_eq_left denied]
      rfl
  | arrayType _ _ _ decl _ =>
    apply array_type_declaration_positive decl
    rw [← array_type_declaration_complete decl, (source.noTypeDeclarations bounded arguments).1]
    rfl
  | subtype _ _ _ decl _ _ =>
    apply subtype_declaration_positive decl
    rw [← subtype_declaration_complete decl, (source.noTypeDeclarations bounded arguments).2]
    rfl
  | next _ _ _ _ _ _ _ decl _ _ =>
    cases decl with
    | string _ read =>
      cases read with
      | declaration _ _ _ _ _ _ _ _ expression _ => exact acquisition_no_text source names expression
    | character read =>
      cases read with
      | declaration same ready _ _ => exact source.noCharacterHeader ready (congrArg CharacterDeclarationParts.typeAfter same.symm)
  | boolean _ _ _ _ _ _ read _ _ =>
    cases read with
    | declaration ready _ => exact source.noBooleanHeader arguments ready
  | scalar _ _ _ _ read _ _ =>
    cases read with
    | declaration _ _ typed _ => exact source.noIntegerHeader subtypes typed.typeMark
  | array _ _ _ _ _ read _ _ =>
    cases read with
    | declaration same ready _ _ _ _ _ => exact (source.noArrayHeaders arrays arguments).1 (same.symm ▸ ready)
  | booleanArray _ _ _ _ _ read _ _ =>
    cases read with
    | declaration same ready _ _ _ _ _ _ _ => exact (source.noArrayHeaders arrays arguments).2 (same.symm ▸ ready)

end Silver.Predicate
