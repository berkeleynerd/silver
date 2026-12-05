module

public import Silver.ScalarInitializerPhysicalTextReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PhysicalText
open Occurrence Occurrence.Mixed Predicate Compose NativeText

private theorem characterLength {text c g k p after reading}
    (syntaxAt : TextSyntax text c g k p after reading) (kind : k = .character) (names caller check flow) :
    reading.term.inferLength names caller check flow = (reading.term.check names caller check flow).map TextEstimate.length := by
  induction syntaxAt with
  | characterLiteral | characterName | element => rfl
  | grouped _ _ _ ih => exact ih kind
  | stringLiteral | stringName | slice | image | concatenate => contradiction

theorem textIntegerOriginal {file : OriginalFile} {ctx state before} {s : Scope}
    (original : file.Valid) (stored : StoredPrefix file ctx state before) :
    let c := textObjectContext file.prefixBytes state
    ((storedReaders file ctx s state before).integers c ⟨0,0⟩).Original (callerAt c) ExpressionActual.integer := by
  let c := textObjectContext file.prefixBytes state
  let bodies := s.earlier (Packages.initialState ctx.schema)
  let model := fun f => ArrayBindings.InitializerCells.flow c f before.cells
  let lengths := initializerLengths file.prefixBytes c
  have env := storedReachedContext original stored bodies (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state)
  have good : (reachedSource file c s.catalog ⟨0,0⟩ model bodies lengths).Valid c model bodies := reachedDepth_valid env _
  dsimp only
  intro p v started bounded selected
  exact good.integer .allElements (booleanDeclarationFacts state) (ScalarMetadata.initial_compatible ..) (boolean_declaration_facts_bounded state) started bounded selected

attribute [local irreducible] NativeTextObjects.characterResult textGrammar integerResult checkAt reachedSource

/-- Recover the original Character expression and its checked elaboration
estimate. The physical observation only assumes the successful input cursor. -/
theorem characterOperand {file : OriginalFile} {ctx state before} {s : Scope}
    (original : file.Valid) (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout)
    (same : CatalogOperands.Matched ctx s state) (started : file.first ≤ TextKind.character.valueFirst file.prefixBytes state)
    (positive : (NativeTextObjects.characterResult (readers file) file.prefixBytes state before.cells s.catalog).after ≠ 0) :
    let g := storedReaders file ctx s state before
    let native := NativeTextObjects.characterResult (readers file) file.prefixBytes state before.cells s.catalog
    ∃ v estimate, NativeTextObjects.operand file state before ctx s .character g = some ⟨v, estimate, textObjectReads file.prefixBytes state s.catalog v⟩ ∧
      native.after = v.after ∧ native.reads = textObjectReads file.prefixBytes state s.catalog v ∧
        NativeObjects.characterFields native.toValueResult =
        NativeObjects.characterFields (characterValue v.after v.value.term.term.nonliteral) := by
  let c := textObjectContext file.prefixBytes state
  let g := (storedReaders file ctx s state before).integers c ⟨0,0⟩
  let bodies := s.earlier (Packages.initialState ctx.schema)
  let flow := initializerFlow state (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) before.cells
  let p := TextKind.character.valueFirst file.prefixBytes state
  let origin : ReadEffects.Context := ⟨c, s.catalog, none⟩
  let integer := fun i => integerResult origin bodies flow (g.read i)
  have bounds := TextKind.valueFirst_bound file.prefixBytes state .character
  have eq := characterResult (file := file) (before := before) same
  change NativeTextObjects.characterResult (readers file) file.prefixBytes state before.cells s.catalog = CharacterAtom.read file.prefixBytes c integer p at eq
  rw [eq] at positive
  obtain ⟨v, row⟩ := OutputStatement.read_character_original origin g bodies flow stored.texts.metadata
    (textIntegerOriginal (s := s) original stored) p started bounds positive
  have parsed := ((textGrammar c g .character).recognizes bounds).mpr row.source
  have data := textGrammar_original bounds parsed
  have check := (characterLength data.source rfl (TextNames.ofBindings state.names) (callerAt c)
    (checkAt (expressionActualOps (callerAt c)) v.value.entries bodies) flow).symm.trans row.inferred
  obtain ⟨estimate, accepted, _⟩ := Option.map_eq_some_iff.mp check
  have checked := (OperandReading.storedText stored layout v data.entries).symm.trans accepted
  refine ⟨v, estimate, ?_, eq ▸ row.cursor, eq ▸ row.mask, ?_⟩
  · change ((textGrammar c g .character).read p).bind _ = _
    rw [parsed]
    simp [checked]
  · change NativeObjects.characterFields (NativeTextObjects.characterResult (readers file) file.prefixBytes state before.cells s.catalog).toValueResult = _
    rw [eq, ← row.cursor]
    exact characterFields_of_read _ _ integer p bounds positive _
