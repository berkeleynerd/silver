module

public import Silver.ScalarInitializerCharacterFields
public import Silver.ComposeNameBridge

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PhysicalText
open Occurrence Occurrence.Mixed Predicate Compose NativeText

/-- The text helpers receive these tables as explicit arguments. Calls inside
Integer operands keep the separate Exec_Context, input policy and interval store. -/
def tables (c : ParseContext) (names : BindingEnvironment) (scalars : ScalarExpression.Environment)
    (arrays : ArrayBindings.Table) (elaborating : Bool) (declCount contextFirst : Nat) : ParseContext :=
  {c with
    names := names
    scalarNames := scalars
    arrayNames := arrays.items
    arrayTypes := arrays.types
    elaborating := elaborating
    declarationCount := declCount
    contextFirst := contextFirst}

/-- Image_At consumes its ready-made Integer_Hidden argument. The caller's
Boolean table and pending name mask have already contributed to this bit. -/
def withHidden (c : ParseContext) (hidden : Bool) : ParseContext :=
  {c with outerIntegerHidden := hidden, booleanNames := [], maskFirst := 0}

theorem image_hidden (text : Source) (c : ParseContext) (p : Nat) (integer : Nat → ScalarExpression.Native.FullResult) :
    ImageAtom.read text (withHidden c (c.integerHidden text)) p integer = ImageAtom.read text c p integer := by
  let c' := withHidden c (c.integerHidden text)
  have bit : c'.integerHidden text = c.integerHidden text := by simp [c', withHidden, ParseContext.integerHidden, BooleanBindings.hidesInteger]
  have guards : ImageAtom.Guard.test text c' p (ImageAtom.readPrefix text p) =
      ImageAtom.Guard.test text c p (ImageAtom.readPrefix text p) := by
    funext guard
    cases guard <;> first | exact bit | rfl
  unfold ImageAtom.read
  dsimp only
  change (if ImageAtom.guards.any (ImageAtom.Guard.test text c' p _) then _ else _) = _
  rw [guards]

theorem value_hidden (text : Source) (c : ParseContext) (p : Nat) (integer : Nat → ScalarExpression.Native.FullResult) :
    ValueAtom.read text (withHidden c (c.integerHidden text)) p integer = ValueAtom.read text c p integer := by
  let h := IndexedAtom.headAt text c p
  let quoted := literalAt text h.first
  change (match ValueAtom.choose text c quoted h with
    | .quoted => _
    | .slice => IndexedAtom.read text c p false integer
    | .reference => ValueAtom.reference h
    | .image => ImageAtom.read text (withHidden c (c.integerHidden text)) p integer) =
    (match ValueAtom.choose text c quoted h with
    | .quoted => _
    | .slice => _
    | .reference => _
    | .image => _)
  cases ValueAtom.choose text c quoted h <;> first | rfl | exact image_hidden text c p integer

theorem declaration_hidden {text : Source} {s : ParserState} {args : Bool}
    (name : newNameAllowed text s (declarationFirst text s) (declarationAfter text s) args = true) :
    (textObjectContext text s).integerHidden text = declarationIntegerHidden text s := by
  let f := declarationFirst text s
  let a := declarationAfter text s
  have extent : 0 < f ∧ f < a := newNameAllowed_span _ _ _ _ _ name
  have spelling := Expressions.declaration_nameIs_integer text s args f a rfl rfl name
  change (s.hiding.integerHidden || BooleanBindings.hidesInteger text s.booleanNames ||
    (decide ((if 0 < f ∧ f < a then f else 0) ≠ 0) &&
      Named.nameIs text (if 0 < f ∧ f < a then f else 0) (if 0 < f ∧ f < a then a else 0) _)) =
    (decide (f ≠ 0 ∧ a > f ∧ fixedAfter text f "integer" true = a) || BooleanBindings.hidesInteger text s.booleanNames || s.hiding.integerHidden)
  have present : f ≠ 0 := Nat.ne_of_gt extent.1
  rw [ite_eq_left extent, ite_eq_left extent, spelling]
  simp [present, extent.2, Bool.or_comm, Bool.or_assoc]

noncomputable def readers (file : OriginalFile) : NativeTextObjects.Readers where
  character := fun bytes p names scalars arrays cells elaborating facts count ctx catalog =>
    let text := tables ctx names scalars arrays elaborating count ctx.contextFirst
    CharacterAtom.read bytes text (CatalogOperands.calls (CatalogOperands.fileAt file bytes) ctx catalog ⟨0,0⟩ facts cells).integer p
  string := fun bytes p names scalars hidden arrays cells elaborating first facts count ctx catalog =>
    let text := tables ctx names scalars arrays elaborating count first
    let raw := (CatalogOperands.calls (CatalogOperands.fileAt file bytes) ctx catalog ⟨0,0⟩ facts cells).integer
    expression bytes elaborating (fun i => ValueAtom.read bytes (withHidden text hidden) i raw) p

private theorem originalTables (text : Source) (state : ParserState) :
    let c := textObjectContext text state
    tables c state.names state.scalarNames state.arrayNames.table true c.declarationCount state.contextFirst = c := rfl

attribute [local irreducible] reachedSource integerResult ValueAtom.read expression

private theorem integerInput {file : OriginalFile} {ctx : EntryContext} {s : Scope} {state : ParserState} {before : Facts}
    (same : CatalogOperands.Matched ctx s state) :
    let c := textObjectContext file.prefixBytes state
    let g := (storedReaders file ctx s state before).integers c ⟨0,0⟩
    let bodies := s.earlier (Packages.initialState ctx.schema)
    let flow := initializerFlow state (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) before.cells
    (CatalogOperands.calls file c s.catalog ⟨0,0⟩ (booleanDeclarationFacts state) before.cells).integer =
      fun i => integerResult ⟨c, s.catalog, none⟩ bodies flow (g.read i) := by
  have calls := CatalogOperands.calls_matched (file := file) (before := before.cells) same
    (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) ⟨0,0⟩
  change CatalogOperands.calls file (textObjectContext file.prefixBytes state) s.catalog ⟨0,0⟩
    (booleanDeclarationFacts state) before.cells = _ at calls
  dsimp only
  rw [calls]
  dsimp only [NativeInput.callsAt, NativeInput.concrete, storedReaders, initializerFlow, textObjectContext]

theorem characterResult {file : OriginalFile} {ctx : EntryContext} {s : Scope} {state : ParserState} {before : Facts}
    (same : CatalogOperands.Matched ctx s state) :
    let c := textObjectContext file.prefixBytes state
    let g := (storedReaders file ctx s state before).integers c ⟨0,0⟩
    let bodies := s.earlier (Packages.initialState ctx.schema)
    let flow := initializerFlow state (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) before.cells
    NativeTextObjects.characterResult (readers file) file.prefixBytes state before.cells s.catalog =
      CharacterAtom.read file.prefixBytes c (fun i => integerResult ⟨c, s.catalog, none⟩ bodies flow (g.read i))
        (TextKind.character.valueFirst file.prefixBytes state) := by
  simp only [NativeTextObjects.characterResult, readers, CatalogOperands.fileAt, ↓reduceIte]
  rw [show (textObjectContext file.prefixBytes state).contextFirst = state.contextFirst from rfl,
    originalTables, integerInput (before := before) same]


theorem stringResult {file : OriginalFile} {ctx : EntryContext} {s : Scope} {state : ParserState} {before : Facts}
    (same : CatalogOperands.Matched ctx s state) {args : Bool}
    (name : newNameAllowed file.prefixBytes state (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) args = true) :
    let c := textObjectContext file.prefixBytes state
    let g := (storedReaders file ctx s state before).integers c ⟨0,0⟩
    let bodies := s.earlier (Packages.initialState ctx.schema)
    let flow := initializerFlow state (declarationFirst file.prefixBytes state) (declarationAfter file.prefixBytes state) before.cells
    let integer := fun i => integerResult ⟨c, s.catalog, none⟩ bodies flow (g.read i)
    NativeTextObjects.stringResult (readers file) file.prefixBytes state before.cells s.catalog =
      expression file.prefixBytes true (fun i => ValueAtom.read file.prefixBytes c i integer)
        (TextKind.string.valueFirst file.prefixBytes state) := by
  simp only [NativeTextObjects.stringResult, readers, CatalogOperands.fileAt, ↓reduceIte]
  rw [originalTables, integerInput (before := before) same, ← declaration_hidden name]
  simp only [value_hidden]


end Silver.ScalarFunctions.Initializers.PhysicalText
