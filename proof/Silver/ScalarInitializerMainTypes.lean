module

public import Silver.ScalarInitializerMainBody
public import Silver.ComposeArrayTypeChecks
public import Silver.ComposeSubtypeChecks

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Predicate Compose Packages Integer ArrayBindings

/-- Type and callable declarations can extend their own metadata without
allocating a value, changing the process argument, or altering a stored row. -/
structure SameObjects (before after : ParserState) : Prop where
  names : after.names = before.names
  scalars : after.scalarNames = before.scalarNames
  booleans : after.booleanNames = before.booleanNames
  arrays : after.arrayNames.names = before.arrayNames.names
  used : after.arrayNames.used = before.arrayNames.used
  arguments : after.dynamicFirst = before.dynamicFirst

theorem StoredPrefix.sameObjects {file ctx before after facts} (p : StoredPrefix file ctx before facts)
    (same : SameObjects before after)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes after.subtypeNames)
    (table : ArrayBindings.ValidTable file.prefixBytes after.arrayNames.table) : StoredPrefix file ctx after facts := by
  refine ⟨⟨p.scalars.captured, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, table, ?_⟩, ⟨?_, ?_, ?_⟩, subtypes, ?_, ⟨?_, ?_, ?_⟩⟩
  · rw [same.arrays]; exact p.scalars.mode
  · rw [same.arrays]; exact p.scalars.arrays
  · rw [same.scalars]; exact p.scalars.count
  · rw [same.scalars]; exact p.scalars.scalars
  · rw [same.scalars]; exact p.scalars.flags
  · rw [same.booleans]; exact p.bits.count
  · rw [same.arrays, same.booleans]; exact p.bits.analysis
  · rw [same.used]; exact p.arrays.used
  · change ∀ item ∈ after.arrayNames.names, item.viewSlot = 0 → item.offset + item.length ≤ after.arrayNames.used
    rw [same.arrays, same.used]; exact p.arrays.environment.2
  · rw [same.names]; exact p.texts.names
  · rw [same.names]; exact p.texts.count
  · rw [same.names]; exact p.texts.metadata
  · change ctx.path = (if after.dynamicFirst ≠ 0 then PathFacts.Context.initial maxSourceLength else entryContext)
    rw [same.arguments]; exact p.path
  · rw [same.arguments]; exact p.reader.arguments
  · rw [same.scalars]; exact p.reader.scalars
  · rw [same.names]; exact p.reader.sizes

inductive MainType | array | subtype

def MainType.checks (text : Source) (state : ParserState) (facts : Facts) : MainType → List Integer.Obligation
  | .array =>
    let parts := arrayTypeDeclarationParts text state
    staticSourceChecks text state facts false parts.start ++
      staticSourceChecks text state facts false (fixedAfter text parts.lower.after ".." false)
  | .subtype => integerConstraintChecks text state facts (subtypeDeclarationParts text state).typeAfter

/-- These are the two original Declaration_At alternatives between callables
and objects. Array type spelling is tested first. -/
def readMainType (text : Source) (arguments : Bool) (state : ParserState) : Option (MainType × ParserState) :=
  let array := arrayTypeDeclarationAt text state arguments
  if array.position ≠ 0 then some (.array, array)
  else
    let subtype := subtypeDeclarationAt text state arguments
    if subtype.position ≠ 0 then some (.subtype, subtype) else none

attribute [local irreducible] fixedAfter scalarTypeAt scalarConstraintAt ScalarExpression.ArrayGrammar.read

private theorem arrayTypeBound (text : Source) (state : ParserState) :
    (arrayTypeDeclarationParts text state).following ≤ text.length + 1 :=
  fixedAfter_result_bound text (arrayTypeDeclarationParts text state).component.after ";" false (by decide)

private theorem subtypeBound (text : Source) (state : ParserState) :
    (subtypeDeclarationParts text state).following ≤ text.length + 1 :=
  fixedAfter_result_bound text (subtypeDeclarationParts text state).constraint.after ";" false (by decide)

attribute [local irreducible] arrayTypeDeclarationParts subtypeDeclarationParts arrayTypeDeclarationAt subtypeDeclarationAt

private def MainType.Result (file : OriginalFile) (ctx : EntryContext) (state : ParserState) (before : Facts)
    (kind : MainType) (next : ParserState) : Prop :=
  state.position < next.position ∧ next.position ≤ file.prefixBytes.length + 1 ∧
    StoredPrefix file ctx next before ∧ Integer.discharged (kind.checks file.prefixBytes state before) = true

private theorem mainArrayType {file ctx arguments state before next}
    (source : ArrayTypeDeclarationAt file.prefixBytes arguments state next) (seed : StoredPrefix file ctx state before) :
    MainType.Result file ctx state before .array next := by
  have types := array_type_declaration_types_valid source seed.arrays.environment.1.1 seed.subtypes
  have subtypes := array_type_declaration_subtypes_valid source seed.subtypes
  cases source with
  | @declaration parts _ _ fromText ready lower upper component =>
    have added := types.2 parts.item (by simp [ArrayTypeDeclarationParts.next])
    have room : state.arrayNames.types.length < maxTypes := by
      have capacity := types.1
      simp only [ArrayTypeDeclarationParts.next, List.length_append, List.length_singleton] at capacity
      omega
    have table := seed.arrays.environment.1.appendType room added.1 added.2
    refine ⟨ready.2.1, fromText ▸ arrayTypeBound _ _, seed.sameObjects ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ subtypes table, ?_⟩
    simp only [MainType.checks, fromText, Integer.discharged_append]
    obtain ⟨_, _, _, _, _, _, _, _, _, loStatic, hiStatic, _⟩ := ready
    rw [staticSourceChecks_discharge lower loStatic seed.scalars.count,
      staticSourceChecks_discharge upper hiStatic seed.scalars.count, Bool.true_and]

private theorem mainSubtype {file ctx arguments state before next}
    (source : SubtypeDeclarationAt file.prefixBytes arguments state next) (seed : StoredPrefix file ctx state before) :
    MainType.Result file ctx state before .subtype next := by
  have subtypes := subtype_declaration_valid source seed.subtypes
  cases source with
  | @declaration parts fromText ready bounds =>
    refine ⟨ready.2.2.2.2.2.2.1, fromText ▸ subtypeBound _ _, seed.sameObjects ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ subtypes seed.arrays.environment.1, ?_⟩
    simp only [MainType.checks, fromText]
    exact integerConstraintChecks_discharge bounds seed.scalars.count

theorem readMainType_sound {file ctx arguments state before kind next}
    (read : readMainType file.prefixBytes arguments state = some (kind, next))
    (seed : StoredPrefix file ctx state before) :
    state.position < next.position ∧ next.position ≤ file.prefixBytes.length + 1 ∧
    StoredPrefix file ctx next before ∧ Integer.discharged (kind.checks file.prefixBytes state before) = true := by
  dsimp only [readMainType] at read
  split at read
  · rename_i selected
    cases read
    exact mainArrayType (array_type_declaration_sound _ _ _ selected) seed
  · split at read
    · rename_i selected
      cases read
      exact mainSubtype (subtype_declaration_sound _ _ _ selected) seed
    · contradiction

end Silver.ScalarFunctions.Initializers
