module

public import Silver.ScalarInitializerHeaderConditionSites

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence Occurrence.Mixed

/-- The condition reader is selected at the declaration's own parse context.
For a text target, the native declaration bounded its installed length. -/
def Target.HeaderSites (text : Source) (state : ParserState) : (t : Target) → t.Operand → Prop
  | .boolean .., term => HeaderConditionSites text (booleanDeclarationContext state (booleanDeclarationParts text state)) term
  | .booleanArray _, terms => let parts := arrayDeclarationParts text state
    ∀ t : BooleanOperand, List.Mem t terms → HeaderConditionSites text (initializationContext state parts.first parts.after) t
  | .text _ cell, _ => ∀ n, n ≤ maxSourceLength → cell.domain.lengthBound.length n ≤ maxSourceLength
  | _, _ => True

private theorem storedConditionSites {file : OriginalFile} {ctx scope state before c mask p parsed}
    (read : ((storedReaders file ctx scope state before).booleans c mask).At p parsed) :
    HeaderConditionSites file.prefixBytes c parsed.value.term := by
  obtain ⟨condition, reached, rfl⟩ := read
  exact reachedHeaderSites .allElements reached

private theorem checkedBooleanRead {g : Grammar text BooleanOperand} {caller bodies p flow result}
    (checked : checkBoolean g caller bodies p flow = some result) : g.read p = some result.original := by
  obtain ⟨parsed, found, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨branches, _, resultEq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj resultEq
  exact found

attribute [local irreducible] reachedSource storedReaders

/-- A newly written text object has the capacity of its installed native
binding, including the argument-dependent length of a dynamic binding. -/
private theorem installedCapacity {names : Bindings.BindingEnvironment} {info : Bindings.BindingInfo}
    (metadata : NamesBoundsValid (names ++ [info])) (size : info.staticLength ≤ maxSourceLength)
    (n : Nat) (bounded : n ≤ maxSourceLength) : (TextCell.ofBinding info).domain.lengthBound.length n ≤ maxSourceLength := by
  have latest : (names ++ [info]).get (names.length + 1) = some info := by simp [Bindings.BindingEnvironment.get]
  cases mode : info.dynamic with
  | true => simpa only [TextCell.ofBinding, mode, ↓reduceIte, TextDomain.lengthBound, Bindings.Bound.length] using bounded
  | false =>
    simpa only [TextCell.ofBinding, mode, Bool.false_eq_true, ↓reduceIte, TextDomain.lengthBound,
      Bindings.Bound.length, BindingInfo.boundsValid_length (metadata _ _ latest) mode] using size

theorem StoredObject.headerSites {file : OriginalFile} {arguments state facts ctx scope} (object : StoredObject)
    (read : object.ReadBy file arguments state facts ctx scope (storedReaders file ctx scope state facts))
    (bound : state.position ≤ file.prefixBytes.length + 1) (before : StoredPrefix file ctx state facts)
    (next : StoredPrefix file ctx (object.control file state (scope.caller ctx facts)) (object.after file state scope ctx facts)) :
    let row := object.row file state scope
    row.target.HeaderSites file.prefixBytes state row.rhs := by
  cases object with
  | integer => trivial
  | array array =>
    cases array with
    | integers => trivial
    | booleans values =>
      have pos := (Expressions.model_arrayParts_valid _ _ bound before.subtypes before.arrays.environment.1.1).position
      have source := (readArrayDeclaration_iff pos).mp read
      have members := source.2.1.extent (arrayComponentsFirst_bound _ _ _ pos)
      change ∀ term : BooleanOperand, List.Mem term ((values.rows.map Prod.fst).map Component.term) →
        HeaderConditionSites file.prefixBytes (initializationContext state (arrayDeclarationParts file.prefixBytes state).first
          (arrayDeclarationParts file.prefixBytes state).after) term
      intro term present
      obtain ⟨part, inner, rfl⟩ := List.mem_map.mp present
      obtain ⟨row, listed, rfl⟩ := List.mem_map.mp inner
      exact storedConditionSites ((members.2.2.1 row listed).2.2.2.1)
  | boolean value =>
    have source := readBooleanDeclaration_iff.mp read
    have pos : (booleanDeclarationParts file.prefixBytes state).valueFirst ≤ file.prefixBytes.length + 1 :=
      fixedAfter_result_bound _ _ ":=" false (by decide)
    have found := checkedBooleanRead source.check
    exact storedConditionSites ((Grammar.recognizes _ pos).mp found)
  | text kind value =>
    exact installedCapacity next.texts.metadata (next.reader.sizes _ (List.mem_append_right _ (List.mem_singleton_self _)))

end Silver.ScalarFunctions.Initializers
