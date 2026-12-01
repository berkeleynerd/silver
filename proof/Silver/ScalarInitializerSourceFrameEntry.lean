module

public import Silver.ScalarInitializerSourceObjectSequence

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

/-- A fresh object frame can retain the enclosing named types and subtype
metadata. Neither the formal-name catalogue nor those types allocate a cell. -/
theorem StoredPrefix.empty {file : OriginalFile} {ctx : EntryContext} {state : Compose.ParserState}
    (scalars : state.scalarNames = []) (bits : state.booleanNames = []) (texts : state.names = [])
    (arrays : state.arrayNames.names = []) (used : state.arrayNames.used = 0)
    (types : ArrayBindings.ValidTypes file.prefixBytes state.arrayNames.types)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes state.subtypeNames)
    (path : ctx.path = (Compose.booleanDeclarationFacts state).path)
    (arguments : decide (state.dynamicFirst ≠ 0) = ctx.hasArguments) : StoredPrefix file ctx state emptyFacts := by
  refine ⟨⟨initial_capturedPrefix .., ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨used, ⟨⟨types, ?_, ?_⟩, ?_⟩⟩,
    ⟨?_, ?_, ?_⟩, subtypes, path, ⟨arguments, ?_, ?_⟩⟩
  · simp [arrays]
  · rw [arrays]; rfl
  · rw [scalars]; exact Nat.zero_le _
  · intro i _
    change ScalarExpression.ranges state.scalarNames i = none
    simp [scalars, ScalarExpression.ranges] <;> omega
  · rw [bits]; exact Nat.zero_le _
  · rw [arrays, bits]
    change BooleanBindings.analysis [] = ({} : Boolean.Analysis)
    unfold BooleanBindings.analysis
    congr 1 <;> funext i <;> simp <;> omega
  · change state.arrayNames.names.length ≤ _
    rw [arrays]; exact Nat.zero_le _
  · intro i member
    change i ∈ List.range state.arrayNames.names.length at member
    simp [arrays] at member
  · intro item member
    change item ∈ state.arrayNames.names at member
    simp [arrays] at member
  · rw [texts]; funext i; simp [emptyFacts, initialFacts, TextNames.ofBindings, Bindings.BindingEnvironment.get]
  · rw [texts]; exact Nat.zero_le _
  · rw [texts]; intro slot info found
    simp [Bindings.BindingEnvironment.get] at found

  · rw [scalars]; exact Predicate.ScalarMetadata.headerReady_empty
  · rw [texts]; intro _ member; cases member

private theorem emptyPath {state : Compose.ParserState} (absent : state.dynamicFirst = 0) :
    entryContext = (Compose.booleanDeclarationFacts state).path := by
  simp [entryContext, Compose.booleanDeclarationFacts, Predicate.ActiveFlow.initial, absent]

/-- The optional argument declaration installs its source-selected fallback
or input in slot one. All other object tables and their physical allocation
carry forward from the incoming frame, including imported scalar bindings. -/
theorem ArgumentSourceRow.storedPrefix {file ctx facts before after fallback}
    (row : ArgumentSourceRow file ctx facts before after fallback)
    (scalars : StoredScalarPrefix before facts) (bits : StoredBooleanPrefix before facts)
    (arrays : StoredArrayPrefix file.prefixBytes before facts) (names : Compose.NamesBoundsValid before.names)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes before.subtypeNames)
    (path : ctx.path = PathFacts.Context.initial maxSourceLength)
    (arguments : ctx.hasArguments = true) (ready : Predicate.ScalarMetadata.HeaderReady before.scalarNames) :
    StoredPrefix file ctx after ((argumentRow file before after).next ctx facts ()) := by
  have projected := row.projected
  cases row.source with
  | argument parts allowed following vacant literal =>
    have positive := (Compose.newNameAllowed_span _ _ _ _ _ allowed).1
    refine ⟨⟨⟨scalars.captured.stored, scalars.captured.high⟩, scalars.mode, scalars.arrays, scalars.count, scalars.scalars⟩,
      ⟨bits.count, bits.analysis⟩, ⟨arrays.used, arrays.environment⟩, ⟨projected, ?_, ?_⟩, subtypes, ?_, ⟨?_, ready, ?_⟩⟩
    · change (before.names ++ [_]).length ≤ Compose.maxBindings
      rw [vacant]; exact (show 1 ≤ Compose.maxBindings by decide)
    · apply Compose.namesBoundsValid_append names
      exact ⟨show InRange 1 by decide, show InRange 0 by decide, rfl⟩
    · change ctx.path = (if _ ≠ 0 then PathFacts.Context.initial maxSourceLength else _)
      simpa only [ne_eq, Nat.ne_of_gt positive, not_false_eq_true, ↓reduceIte] using path
    · exact (decide_eq_true (Nat.ne_of_gt positive)).trans arguments.symm
    · intro info member
      rcases List.mem_append.mp member with old | fresh
      · rw [vacant] at old; cases old
      · obtain rfl := List.mem_singleton.mp fresh; exact Nat.zero_le _

/-- In the single-unit route, the header cursor and unit qualification can
change independently of the initially empty object frame. -/
theorem singleMainStoredPrefix (bytes : Source) (position contextFirst : Nat) (schema : StateSchema)
    (globals : Integer.Analysis) (booleans : Boolean.Analysis) :
    StoredPrefix (.single bytes) (mainContext schema globals booleans false)
      {Compose.initialState with position, contextFirst} emptyFacts := by
  apply StoredPrefix.empty rfl rfl rfl rfl rfl
  · exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
  · exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
  · exact emptyPath rfl
  · rfl

end Silver.ScalarFunctions.Initializers
