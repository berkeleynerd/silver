module

public import Silver.ScalarInitializerPayloadReadings
public import Silver.ScalarInitializerHeaderObjectSites

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence Occurrence.Mixed

private theorem intRead {g : Grammar text IntegerOperand} {caller bodies p flow result}
    (checked : checkInteger g caller bodies p flow = some result) : g.read p = some result.original := by
  obtain ⟨parsed, found, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨bounds, _, h⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj h
  exact found

private theorem storedInts {file : OriginalFile} {ctx scope state facts parse mask} :
    EntryGrammar (HeaderEntry file.prefixBytes parse.names) ((storedReaders file ctx scope state facts).integers parse mask) := by
  intro p r bound original
  exact reachedIntegerEntries .allElements _ bound original

private theorem storedFlags {file : OriginalFile} {ctx scope state facts parse mask} :
    EntryGrammar (HeaderEntry file.prefixBytes parse.names) ((storedReaders file ctx scope state facts).booleans parse mask) := by
  rintro p r bound ⟨reading, chosen, rfl⟩
  exact reachedConditionEntries .allElements bound chosen

private theorem aggregateEntries {text} {P} {g : Grammar text α} {check : Component α → Option β} {n p out}
    (elements : EntryGrammar P g) (bound : p ≤ text.length + 1) (read : AggregateValuesAt g check n p out) :
    EntriesAt P (componentEntries (out.rows.map Prod.fst)) := by
  have parts := read.extent bound
  intro e member
  obtain ⟨part, found, within⟩ := List.mem_flatMap.mp member
  obtain ⟨row, listed, rfl⟩ := List.mem_map.mp found
  obtain ⟨_, advanced, last, source, _⟩ := parts.2.2.1 row listed
  exact elements (Nat.le_trans (Nat.le_of_lt advanced) (Nat.le_trans last parts.2.1)) source e within

attribute [local irreducible] storedReaders

/-- Each call in the declaration's executable occurrence table retains all
Boolean actuals at their written sites, including endpoints and aggregate
components that contributed only part of the complete table. -/
theorem StoredObject.headerPayloads {file : OriginalFile} {arguments state facts ctx scope} (object : StoredObject)
    (read : object.ReadBy file arguments state facts ctx scope (storedReaders file ctx scope state facts))
    (bound : state.position ≤ file.prefixBytes.length + 1) (prefixRows : StoredPrefix file ctx state facts) :
    EntriesAt (HeaderEntry file.prefixBytes state.names) (object.row file state scope).scope.entries := by
  cases object with
  | integer value =>
    have source := readIntegerDeclaration_iff.mp read
    have pos : value.head.valueFirst ≤ file.prefixBytes.length + 1 := source.header ▸
      (IntegerHeader.value_extent bound (source.header ▸ source.visible) (source.header ▸ source.assignment)).2
    have raw := intRead source.check
    exact storedInts pos ((Grammar.recognizes _ pos).mp raw)
  | boolean value =>
    have source := readBooleanDeclaration_iff.mp read
    have pos : (booleanDeclarationParts file.prefixBytes state).valueFirst ≤ file.prefixBytes.length + 1 :=
      fixedAfter_result_bound _ _ ":=" false (by decide)
    have raw := checkedBooleanRead source.check
    exact storedFlags pos ((Grammar.recognizes _ pos).mp raw)
  | array array =>
    have pos := (Expressions.model_arrayParts_valid _ _ bound prefixRows.subtypes prefixRows.arrays.environment.1.1).position
    have source := (readArrayDeclaration_iff pos).mp read
    cases array with
    | integers => exact aggregateEntries storedInts (arrayComponentsFirst_bound _ _ _ pos) source.2.1
    | booleans => exact aggregateEntries storedFlags (arrayComponentsFirst_bound _ _ _ pos) source.2.1
  | text kind value =>
    have source := readTextObject_iff.mp read
    have pos := kind.valueFirst_bound file.prefixBytes state
    have parts := (textGrammar_original pos source.parsed).source.parts pos
    intro e member
    obtain ⟨component, inside, found⟩ := List.mem_flatMap.mp member
    obtain ⟨_, advance, last, chosen⟩ := parts.source component inside
    exact storedInts (Nat.le_trans (Nat.le_of_lt advance) (Nat.le_trans last parts.extent.2)) chosen e found

end Silver.ScalarFunctions.Initializers
