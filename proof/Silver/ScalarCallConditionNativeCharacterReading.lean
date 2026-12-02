module

public import Silver.ScalarCallConditionNativeCharacterOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate ScalarExpression.Native
open ScalarExpression (SymbolAt)

private theorem exhausted_integer (origin : ReadEffects.Context) (bodies : Bodies) (flow : Flow)
    (v : Parsed IntegerOperand) (full : maxExpressionOperands ≤ v.value.term.readCount) :
    let raw := integerResult origin bodies flow (some v)
    raw.after = 0 ∨ raw.operands = maxExpressionOperands := by
  simp only [integerResult]
  split
  · exact Or.inl rfl
  · rename_i room
    have limit : v.value.term.readCount ≤ ScalarExpression.maxOperands :=
      Nat.le_of_not_gt (fun large => room (Or.inr large))
    have count : v.value.term.readCount = maxExpressionOperands := Nat.le_antisymm limit full
    cases v.value.term.infer (checkAt (expressionActualOps (callerAt origin.names)) v.value.entries bodies) flow with
    | none => exact Or.inl rfl
    | some => exact Or.inr count

private theorem exhausted_character {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) {p nameEnd start target info v} (bound : p ≤ text.length + 1)
    (name : TextNameAt text origin.names p nameEnd target info) (string : info.isCharacter = false)
    (fixed : info.dynamic = false) (opening : SymbolAt text nameEnd 40 start)
    (mark : GroupScan.contains text start .indexRange = false) (subscript : g.At start v)
    (full : maxExpressionOperands ≤ v.value.term.readCount) :
    (NativeText.CharacterAtom.read text origin.names (fun q => integerResult origin bodies flow (g.read q)) p).after = 0 := by
  let integer := fun q => integerResult origin bodies flow (g.read q)
  have n := name.extent bound
  have sub := symbol_extent n.2 opening
  obtain ⟨_, _, cursor, ready⟩ := NativeText.IndexedAtom.head_selected name fixed string opening
    (show p < start by omega) (element := true) (by simp [mark])
  have exhausted := exhausted_integer origin bodies flow v full
  rw [← (g.recognizes sub.2).mpr subscript] at exhausted
  change (NativeText.CharacterAtom.read text origin.names integer p).after = 0
  rw [character_element_route integer bound name string]
  by_cases missing : (integer start).after = 0 ∨ (integer start).bounds.isEmpty = true
  · simp [NativeText.IndexedAtom.read, ready, cursor, missing, NativeText.ImageAtom.invalidAtom, invalidValue]
  · have counted : (integer start).operands = maxExpressionOperands := exhausted.resolve_left (fun h => missing (Or.inl h))
    simp [NativeText.IndexedAtom.read, ready, cursor, missing, NativeText.IndexedAtom.rejectsElement, counted,
      NativeText.ImageAtom.invalidAtom, invalidValue]

private theorem successful_count {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) {kind p after t}
    (source : TextSyntax text origin.names g kind p after t) (character : kind = .character)
    (bound : p ≤ text.length + 1)
    (positive : (NativeText.CharacterAtom.read text origin.names (fun q => integerResult origin bodies flow (g.read q)) p).after ≠ 0) :
    textOperandCount t.term ≤ maxExpressionOperands := by
  let integer := fun q => integerResult origin bodies flow (g.read q)
  induction source with
  | stringLiteral | stringName | image | slice | concatenate => cases character
  | characterLiteral | characterName => exact (by decide : 1 ≤ maxExpressionOperands)
  | @element p nameEnd start after target info v name string fixed opening mark subscript closing =>
    apply Nat.le_of_not_gt
    intro large
    change maxExpressionOperands < v.value.term.readCount + 1 at large
    exact positive (exhausted_character origin g bodies flow bound name string fixed opening mark subscript (by omega))
  | @grouped kind p start innerAfter after t opening inner closing ih =>
    have openToken := NativeText.ImageAtom.fixed_of_symbol (word := "(") (by decide) (by decide) opening
    have present : fixedAfter text p "(" false ≠ 0 := openToken ▸ (ScalarExpression.symbolAt_iff.mp opening).2
    rw [NativeText.CharacterAtom.read_step _ _ _ _ bound, ite_eq_left present, openToken] at positive
    exact ih character (symbol_extent bound opening).2 (fixedAfter_nonzero positive)

/-- A positive Character_At result supplies all fields used by the enclosing
comparison. An exhausted Integer subscript stays rejected through any grouping. -/
theorem positive_character_fields {file : OriginalFile} (origin : ReadEffects.Context)
    (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (flow : Flow)
    (names : NamesBoundsValid origin.names.names) (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (positive : (NativeText.CharacterAtom.read file.prefixBytes origin.names (fun q => integerResult origin bodies flow (g.read q)) p).after ≠ 0) :
    let native := NativeText.CharacterAtom.read file.prefixBytes origin.names (fun q => integerResult origin bodies flow (g.read q)) p
    ∃ v, OutputStatement.CharacterReading origin g bodies flow p v native ∧
      CharacterFields v.after v.value.term.term native ∧ textOperandCount v.value.term.term ≤ maxExpressionOperands := by
  obtain ⟨v, seen⟩ := OutputStatement.read_character_original origin g bodies flow names integers p start bound positive
  have syntaxAt := textGrammar_original bound (((textGrammar origin.names g .character).recognizes bound).mpr seen.source)
  have count := successful_count origin g bodies flow syntaxAt.source rfl bound positive
  exact ⟨v, seen, (checked_character_fields origin g bodies flow names integers start bound seen.source count seen.inferred).1, count⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
