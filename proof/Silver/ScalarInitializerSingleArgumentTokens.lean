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

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
