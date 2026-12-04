module

public import Silver.ScalarOutputCharacterReading
public import Silver.ScalarInitializerCatalogOperands

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PhysicalText
open Occurrence Occurrence.Mixed Predicate Compose NativeText

private def CharacterFields (v : Atom) : Prop :=
  v.valueFirst = 0 ∧ v.staticLength = 1 ∧ v.dynamicSeen = false ∧
    v.firstIndex = .singleton 1 ∧ v.lastIndex = .singleton 1

private theorem indexedFields (text : Source) (c : ParseContext) (p : Nat) (integer : Nat → ScalarExpression.Native.FullResult) :
    let v := IndexedAtom.read text c p true integer
    v.after ≠ 0 → CharacterFields v := by
  simp only [IndexedAtom.read, ↓reduceIte]
  split
  · exact fun impossible => False.elim (impossible rfl)
  · split
    · exact fun impossible => False.elim (impossible rfl)
    · split
      · exact fun impossible => False.elim (impossible rfl)
      · intro _; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem leafFields (text : Source) (c : ParseContext) (p : Nat) (integer : Nat → ScalarExpression.Native.FullResult) :
    let v := CharacterAtom.leaf text c integer p
    v.after ≠ 0 → CharacterFields v := by
  simp only [CharacterAtom.leaf]
  split
  · exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
  · split
    · exact fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact indexedFields text c p integer

private theorem readFields (text : Source) (c : ParseContext) (integer : Nat → ScalarExpression.Native.FullResult)
    (p : Nat) (bound : p ≤ text.length + 1) (positive : (CharacterAtom.read text c integer p).after ≠ 0) :
    CharacterFields (CharacterAtom.read text c integer p) := by
  rw [CharacterAtom.read_step _ _ _ _ bound] at positive ⊢
  split at positive
  · rename_i opened
    rw [ite_eq_left opened]
    exact readFields text c integer _ (fixedAfter_result_bound _ _ _ _ (by decide))
      (fixedAfter_nonzero positive)
  · rename_i closed
    rw [ite_eq_right closed]
    exact leafFields text c p integer positive
termination_by text.length + 1 - p
decreasing_by
  have advance := Expressions.model_fixed_advances text p "(" false bound (by decide) (by assumption)
  have extent := fixedAfter_result_bound text p "(" false (by decide)
  omega

/-- On success even an indexed or grouped Character stores the canonical
endpoints and length. A failed close can retain the inner value's other fields. -/
theorem characterFields_of_read (text : Source) (c : ParseContext) (integer : Nat → ScalarExpression.Native.FullResult)
    (p : Nat) (bound : p ≤ text.length + 1) (positive : (CharacterAtom.read text c integer p).after ≠ 0) (named : Bool) :
    let v := CharacterAtom.read text c integer p
    NativeObjects.characterFields v.toValueResult = NativeObjects.characterFields (characterValue v.after named) := by
  obtain ⟨first, len, dyn, low, high⟩ := readFields text c integer p bound positive
  simp only [NativeObjects.characterFields, characterValue, first, len, dyn, low, high]

theorem characterRejected_zero {text : Source} {s : ParserState} {args : Bool} {v : ValueResult}
    (zero : v.after = 0) : ¬ NativeTextObjects.characterAllowed text s args v := by
  intro ok
  have positive := ok.2
  rw [zero] at positive
  exact Nat.not_lt_zero _ positive

end Silver.ScalarFunctions.Initializers.PhysicalText
