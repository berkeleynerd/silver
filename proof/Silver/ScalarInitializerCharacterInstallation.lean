module

public import Silver.ScalarInitializerCharacterOriginal

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PhysicalText
open Occurrence Occurrence.Mixed Predicate Compose NativeText

private theorem characterAtZero (text : Source) (c : ParseContext) (integer : Nat → ScalarExpression.Native.FullResult) :
    (CharacterAtom.read text c integer 0).after = 0 := by
  rw [CharacterAtom.read_step _ _ _ _ (Nat.zero_le _)]
  rfl

private theorem characterName {text : Source} {state : ParserState} {arguments : Bool} {v : ValueResult}
    (allowed : NativeTextObjects.characterAllowed text state arguments v) :
    newNameAllowed text state (declarationFirst text state) (declarationAfter text state) arguments = true := by
  cases name : newNameAllowed text state (declarationFirst text state) (declarationAfter text state) arguments with
  | true => rfl
  | false =>
    have guard := allowed.1
    change (!newNameAllowed text state (declarationFirst text state) (declarationAfter text state) arguments || _ || _ || _) = false at guard
    rw [name] at guard
    contradiction

attribute [local irreducible] NativeTextObjects.characterResult NativeTextObjects.operand

/-- The Character declaration's own result gates its source alternative. A
successful result always reconstructs the checked operand and all fields
installed at this reached cursor, including within a packed Main unit. -/
theorem characterInstallation {file : OriginalFile} {ctx state before} {s : Scope}
    (original : file.Valid) (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout)
    (same : CatalogOperands.Matched ctx s state) (start : file.first ≤ state.position)
    (bound : state.position ≤ file.prefixBytes.length + 1) (arguments : Bool) :
    let native := NativeTextObjects.characterResult (readers file) file.prefixBytes state before.cells s.catalog
    let source := NativeTextObjects.characterValueOf (NativeTextObjects.operand file state before ctx s .character (storedReaders file ctx s state before))
    NativeObjects.CharacterInstallation file.prefixBytes state arguments native
      (if (NativeTextObjects.character (readers file) file.prefixBytes state before.cells arguments s.catalog).position ≠ 0 then source else invalidValue.withNoReads) := by
  apply NativeObjects.CharacterInstallation.of_native
  intro allowed
  have positive : (NativeTextObjects.characterResult (readers file) file.prefixBytes state before.cells s.catalog).after ≠ 0 :=
    fun zero => characterRejected_zero zero allowed
  have valueStart : TextKind.character.valueFirst file.prefixBytes state ≠ 0 := by
    intro zero
    apply positive
    rw [characterResult (before := before) same, zero]
    exact characterAtZero _ _ _
  have name := newNameAllowed_span _ _ _ _ _ (characterName allowed)
  have earlier := TextKind.valueFirst_after .character bound name.2 valueStart
  obtain ⟨v, estimate, read, _, reads, fields⟩ := characterOperand original stored layout same (Nat.le_trans start (Nat.le_of_lt earlier)) positive
  rw [read]
  have installed := congr (congrArg ValueResult.withReads fields) reads
  exact installed

end Silver.ScalarFunctions.Initializers.PhysicalText
