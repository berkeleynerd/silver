module

public import Silver.ComposeDeclarations
public import Silver.ProcedureNameIdentifierWords
public import Silver.ProcedureNameTraceTraversal
public import Silver.ComposeNameBridge

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate

/-- Source facts shared by the optional acquisition and the ordinary declaration
dispatcher at the first, empty Main frame. -/
structure Acquisition (text : Source) (s : ParserState) : Prop where
  allowed : newNameAllowed text s (declarationFirst text s) (declarationAfter text s) true = true
  constant : declarationConstantAfter text s ≠ 0
  stringType : fixedAfter text (declarationConstantAfter text s) "string" true ≠ 0
  operation : fixedAfter text (declarationValuePosition text s) "silver_arguments" true ≠ 0 ∨
    fixedAfter text (declarationValuePosition text s) "first_or_default" true ≠ 0

private theorem operationStart {text position hidden context first after}
    (present : Names.operationAfter text position .argument hidden context first after ≠ 0) :
    fixedAfter text position "silver_arguments" true ≠ 0 ∨ fixedAfter text position "first_or_default" true ≠ 0 := by
  by_cases qualified : fixedAfter text position "silver_arguments" true = 0
  · right
    intro bare
    have q : Names.take text position "silver_arguments" true = 0 := qualified
    have b : Names.take text position "first_or_default" true = 0 := bare
    simp [Names.operationAfter, Names.Operation.name, q, b] at present
  · exact Or.inl qualified

section
attribute [local irreducible] Names.operationAfter fixedAfter

private theorem literalStart {text position bytes result} (parse : LiteralReading text position bytes result) :
    position ≠ 0 := by cases parse with | literal positive _ _ _ => exact positive

theorem acquisition_source {text s bytes result} (source : ArgumentAt text s bytes result) : Acquisition text s := by
  cases source with
  | argument parts allowed _ _ literal =>
    let afterType := fixedAfter text (declarationConstantAfter text s) "string" true
    let rhs := fixedAfter text afterType ":=" false
    let hidden := (decide (argumentFirst text s ≠ 0) && decide (argumentAfter text s > argumentFirst text s)) &&
      decide (fixedAfter text (argumentFirst text s) "first_or_default" true = argumentAfter text s)
    let op := Names.operationAfter text rhs .argument hidden s.contextFirst s.packageFirst s.packageAfter
    have start := literalStart literal
    change skipAt text (Names.associationAfter text (fixedAfter text op "(" false) true) ≠ 0 at start
    have opPresent : op ≠ 0 := by
      intro zero
      apply start
      simp only [zero, fixedAfter, ↓reduceIte, Names.associationAfter_zero, skipAt]
    have rhsPresent : rhs ≠ 0 := by
      intro zero
      apply opPresent
      simp only [op, zero, Names.operationAfter_zero]
    have ty : afterType ≠ 0 := fixedAfter_nonzero rhsPresent
    have constant : declarationConstantAfter text s ≠ 0 := fixedAfter_nonzero ty
    rw [← parts] at allowed
    refine ⟨allowed, constant, ty, ?_⟩
    simpa only [declarationValuePosition, ite_eq_left constant] using operationStart opPresent

/-- A reserved declaration introducer cannot be the object identifier accepted
by the acquisition, across trivia, word boundaries and mixed letter case. -/
theorem Acquisition.noKeyword {text s} (source : Acquisition text s) (bounded : s.position ≤ text.length + 1)
    (word : String) (reserved : word ∈ Named.forbiddenSpellings)
    (pattern : IdentifierPattern (word.toList.map Char.toNat) = true) : fixedAfter text s.position word true = 0 := by
  apply Classical.byContradiction
  intro present
  obtain ⟨bytes, spelling⟩ := fixedIdentifier_source bounded pattern present
  have positive := (fixedAfter_fields bounded present).1
  have endpoint : declarationAfter text s = fixedAfter text s.position word true := by
    simp only [declarationAfter, declarationFirst, nameAfter, positive, ↓reduceIte, Named.identifierEnd_complete spelling]
  have comparison := Expressions.nameIs_fixedAfter_of_identifier text _ _ bytes word (Nat.pos_of_ne_zero positive) spelling
  rw [fixedAfter_skipped bounded] at comparison
  have matched := comparison.trans (decide_eq_true (Eq.refl _))
  have forbidden : Named.forbiddenName text (declarationFirst text s) (declarationAfter text s) = true := by
    rw [endpoint]
    exact List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨word, reserved, rfl⟩, matched⟩
  have allowed := source.allowed
  simp only [newNameAllowed, forbidden, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true] at allowed

theorem fixedHead {text : Source} {position : Nat} {word : String} {flag : Bool}
    (bounded : position ≤ text.length + 1) (nonempty : 0 < word.toList.length)
    (present : fixedAfter text position word flag ≠ 0) :
    lowercase (Cursor.byteAt text (skipAt text position)) = (word.toList[0]'nonempty).toNat := by
  have matched := (fixedAfter_fields bounded present).2.2.1
  simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at matched
  simpa only [Nat.add_zero, List.getElem_map] using matched.1.2 ⟨0, by simpa only [List.length_map] using nonempty⟩

theorem Acquisition.typeHead {text s} (source : Acquisition text s) :
    lowercase (Cursor.byteAt text (skipAt text (declarationConstantAfter text s))) = 115 := by
  have bound : declarationConstantAfter text s ≤ text.length + 1 :=
    fixedAfter_result_bound text (declarationColonAfter text s) "constant" true (by decide)
  exact fixedHead (word := "string") bound (by decide) source.stringType

theorem Acquisition.valueHead {text s} (source : Acquisition text s) :
    let first := skipAt text (declarationValuePosition text s)
    lowercase (Cursor.byteAt text first) = 115 ∨ lowercase (Cursor.byteAt text first) = 102 := by
  have bound : declarationValuePosition text s ≤ text.length + 1 := fixedAfter_result_bound text _ ":=" false (by decide)
  obtain qualified | bare := source.operation
  · exact Or.inl (fixedHead bound (by decide) qualified)
  · exact Or.inr (fixedHead bound (by decide) bare)

end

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

theorem Acquisition.noCharacterHeader {text s arguments parts} (source : Acquisition text s)
    (accepted : characterDeclarationRejected text s arguments parts = false)
    (sameType : parts.typeAfter = (characterDeclarationParts text s).typeAfter) : False :=
  characterTypePresent accepted (sameType.trans (typeAt_other source "character" (by decide) (by decide)))

private theorem booleanTypePresent {text s args parts} (accepted : booleanDeclarationReady text s args parts = true) :
    parts.typeAfter ≠ 0 := by
  simp only [booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at accepted
  exact accepted.2.1

theorem Acquisition.noBooleanHeader {text s} (source : Acquisition text s) (arguments : Bool) :
    booleanDeclarationReady text s arguments (booleanDeclarationParts text s) ≠ true :=
  fun accepted => booleanTypePresent accepted (typeAt_other source "boolean" (by decide) (by decide))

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

theorem Acquisition.noIntegerHeader {text s result} (source : Acquisition text s)
    (empty : s.subtypeNames.items = []) (typed : ScalarTypeAt text s (scalarDeclarationTypeFirst text s) result) : False := by
  have builtin := builtinTypeFirst typed empty
  rw [typePosition source, skipAt_idempotent] at builtin
  have stringByte := source.typeHead
  omega

theorem Acquisition.noArrayHeaders {text s} (source : Acquisition text s) (empty : s.arrayNames.types = [])
    (arguments : Bool) :
    (¬ ArrayDeclarationReady text s arguments (arrayDeclarationParts text s)) ∧
      (¬ BooleanArrayDeclarationReady text s arguments (arrayDeclarationParts text s)) := by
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
  exact ⟨fun h => h.2.2.1 ⟨noArray, noType⟩, fun h => h.2.2.1 ⟨noArray, noType⟩⟩

theorem Acquisition.noTypeDeclarations {text s} (source : Acquisition text s) (bounded : s.position ≤ text.length + 1)
    (arguments : Bool) : arrayTypeDeclarationAt text s arguments = invalidState ∧
      subtypeDeclarationAt text s arguments = invalidState := by
  have noArray := source.noKeyword bounded "type" (by decide) (by decide)
  have noSubtype := source.noKeyword bounded "subtype" (by decide) (by decide)
  have array : arrayTypeDeclarationAt text s arguments = invalidState := by
    rw [arrayTypeDeclarationAt_equation]
    apply ite_eq_left
    left
    change fixedAfter text (fixedAfter text (fixedAfter text
      (nameAfter text (skipAt text (fixedAfter text s.position "type" true))) "is" true) "array" true) "(" false = 0
    rw [noArray]
    rfl
  have subtype : subtypeDeclarationAt text s arguments = invalidState := by
    unfold subtypeDeclarationAt
    apply ite_eq_left
    have name : (subtypeDeclarationParts text s).first = 0 := by simp only [subtypeDeclarationParts, noSubtype, skipAt, ↓reduceIte]
    have rejected : newNameAllowed text s (subtypeDeclarationParts text s).first (subtypeDeclarationParts text s).after arguments = false := by
      simp only [name, newNameAllowed, ne_eq, not_true_eq_false, false_and, decide_false, Bool.false_and]
    simp only [rejected, Bool.not_false, Bool.true_or]
  exact ⟨array, subtype⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
