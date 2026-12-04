module

public import Silver.ScalarCallCatalogDeclarations
public import Silver.ScalarCallReachedDeclarations
public import Silver.ScalarInitializerStoredOperandReading

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.CatalogOperands
open Occurrence Occurrence.Mixed Predicate Compose PackageBindings

/-- The enclosing invocation identifies the unit in its packed buffer. A call
on a different buffer is interpreted as a single source file. -/
def fileAt (invocation : OriginalFile) (text : Silver.Source) : OriginalFile :=
  if text = invocation.prefixBytes then invocation else .single text

noncomputable def calls (file : OriginalFile) (c : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (facts : ActiveFlow) (cells : ArrayBindings.InitializerCells.Storage) :=
  NativeInput.callsAt file c catalog {mask := mask} facts (fun f => ArrayBindings.InitializerCells.flow c f cells)
    (CatalogDeclarations.lookup catalog c.arrayTypes) (initializerLengths file.prefixBytes c)

/-- Integer_Initializer supplies the two mask parameters to Read_Integer_Expression.
Its elaboration context and physical element intervals are the same as at the
outer declaration. The condition helpers use the ordinary (empty) input mask. -/
noncomputable def integer (file : OriginalFile) : NativeInteger.Reader :=
  fun text p _ first after _ cells _ facts _ c catalog =>
    (calls (fileAt file text) c catalog ⟨first, after⟩ facts cells).integer p

noncomputable def condition (file : OriginalFile) : NativeArrayReads.ModelReader :=
  fun text c p facts cells catalog => (calls (fileAt file text) c catalog ⟨0, 0⟩ facts cells).boolean p

noncomputable def readers (file : OriginalFile) (text : NativeTextObjects.Readers) : NativeObjects.Readers :=
  ⟨integer file, fun bytes c p facts _ cells catalog => condition file bytes c p facts cells catalog,
    condition file, text⟩

def Matched (ctx : EntryContext) (s : Scope) (state : ParserState) : Prop :=
  SameDeclarations (CatalogDeclarations.lookup s.catalog state.arrayNames.types) (s.earlier (Packages.initialState ctx.schema))

private theorem integer_zero (file : OriginalFile) (c catalog mask facts cells) :
    (calls file c catalog mask facts cells).integer 0 = ScalarExpression.Native.fullInvalid := by
  rfl

attribute [local irreducible] NativeInput.callsAt reachedSource checkInteger checkBoolean calls storedReaders

theorem calls_matched {file ctx state before} {s : Scope} (same : Matched ctx s state)
    (first after : Nat) (mask : NameSpan) :
    let c := initializationContext state first after
    calls file c s.catalog mask (booleanDeclarationFacts state) before =
      NativeInput.callsAt file c s.catalog {mask := mask} (booleanDeclarationFacts state)
        (fun f => ArrayBindings.InitializerCells.flow c f before) (s.earlier (Packages.initialState ctx.schema))
        (initializerLengths file.prefixBytes c) := by
  unfold calls
  exact NativeInput.callsAt_declarations _ _ _ _ _ _ _ same

private theorem rawInteger {file ctx state before} {s : Scope} (stored : StoredPrefix file ctx state before)
    (layout : s.layout = localLayout) (same : Matched ctx s state) (first after : Nat) (valid : 0 < first ∧ first < after)
    (p : Nat) (bound : p ≤ file.prefixBytes.length + 1) :
    let c := initializationContext state first after
    NativeArrayReads.integerRaw (integer file) file.prefixBytes state before.cells p first after s.catalog =
      NativeInteger.Operand.fromSource (s.caller ctx before)
        (checkInteger ((storedReaders file ctx s state before).integers c ⟨first, after⟩) (s.caller ctx before)
          (s.earlier (Packages.initialState ctx.schema)) p (initializerFlow state first after before.cells)) := by
  let c := initializationContext state first after
  have mask : (⟨c.maskFirst, c.maskAfter⟩ : NameSpan) = ⟨first, after⟩ := by
    simp [c, initializationContext, valid.1, valid.2]
  change OperandReading.fields ((calls (fileAt file file.prefixBytes) c s.catalog ⟨c.maskFirst, c.maskAfter⟩
    (booleanDeclarationFacts state) before.cells).integer p) = _
  rw [show fileAt file file.prefixBytes = file from ite_eq_left rfl, mask, calls_matched same]
  exact OperandReading.storedInteger stored layout first after ⟨first, after⟩ p bound

private theorem rawBoolean {file : OriginalFile} {ctx state before} {s : Scope} (original : file.Valid)
    (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout) (same : Matched ctx s state)
    (first after p : Nat) (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let c := initializationContext state first after
    let checked := checkBoolean ((storedReaders file ctx s state before).booleans c ⟨0, 0⟩)
      (s.caller ctx before) (s.earlier (Packages.initialState ctx.schema)) p (initializerFlow state first after before.cells)
    NativeBoolean.observed (condition file file.prefixBytes c p (booleanDeclarationFacts state) before.cells s.catalog) =
      (NativeBoolean.cursor checked, NativeBoolean.queries checked) := by
  simp only [condition, fileAt, ↓reduceIte, calls_matched same]
  exact OperandReading.storedBoolean original stored layout first after ⟨0, 0⟩ p start bound

attribute [local irreducible] integerHeader booleanDeclarationParts arrayDeclarationParts

theorem scalarObserved {file ctx state before} {s : Scope} (stored : StoredPrefix file ctx state before)
    (layout : s.layout = localLayout) (same : Matched ctx s state) (bound : state.position ≤ file.prefixBytes.length + 1) {arguments}
    (header : (integerHeader file.prefixBytes state).allowed file.prefixBytes state arguments = true) :
    let h := integerHeader file.prefixBytes state
    NativeArrayReads.integerRaw (integer file) file.prefixBytes state before.cells h.valueFirst h.name.first h.name.after s.catalog =
      NativeInteger.Operand.fromSource (s.caller ctx before)
        (NativeInteger.checkedOperand file state before ctx s (storedReaders file ctx s state before)) := by
  let h := integerHeader file.prefixBytes state
  have valid := newNameAllowed_span _ _ _ _ _ (IntegerHeader.prefix header).1
  dsimp only [NativeInteger.checkedOperand]
  by_cases zero : h.valueFirst = 0
  · change (integerHeader file.prefixBytes state).valueFirst = 0 at zero
    simp only [zero, ↓reduceIte, NativeArrayReads.integerRaw, NativeInteger.initializer, integer, integer_zero]
    rfl
  · rw [ite_eq_right zero]
    exact rawInteger stored layout same h.name.first h.name.after valid h.valueFirst (IntegerHeader.value_extent bound header zero).2

theorem booleanObserved {file : OriginalFile} {ctx state before} {s : Scope} (original : file.Valid)
    (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout) (same : Matched ctx s state)
    (start : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    {arguments} (header : booleanDeclarationReady file.prefixBytes state arguments (booleanDeclarationParts file.prefixBytes state) = true) :
    let b := booleanDeclarationParts file.prefixBytes state
    let g := storedReaders file ctx s state before
    let checked := checkBoolean (booleanDeclarationGrammar state g.booleans) (s.caller ctx before)
      (s.earlier (Packages.initialState ctx.schema)) b.valueFirst (initializerFlow state b.first b.after before.cells)
    NativeBoolean.observed (condition file file.prefixBytes (booleanDeclarationContext state b) b.valueFirst
      (booleanDeclarationFacts state) before.cells s.catalog) = (NativeBoolean.cursor checked, NativeBoolean.queries checked) := by
  let b := booleanDeclarationParts file.prefixBytes state
  have ok : newNameAllowed file.prefixBytes state b.first b.after arguments = true := by
    simp only [booleanDeclarationReady, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at header
    exact header.1
  have context := initializationContext_boolean ok
  have extent := booleanHeader_extent bound header
  dsimp only [booleanDeclarationGrammar]
  rw [← context]
  exact rawBoolean original stored layout same b.first b.after b.valueFirst (Nat.le_trans start (Nat.le_of_lt extent.1)) extent.2

/-- Scalar and array alternatives use the physical catalogue at this cursor.
Only the two text-reader comparisons remain to assemble the native projection. -/
theorem observed {file : OriginalFile} {ctx state before} {s : Scope} (original : file.Valid)
    (stored : StoredPrefix file ctx state before) (layout : s.layout = localLayout) (same : Matched ctx s state)
    (start : file.first ≤ state.position) (bound : state.position ≤ file.prefixBytes.length + 1)
    (arguments : Bool) (text : NativeTextObjects.Readers) (accepted : TextKind → Bool)
    (character : NativeObjects.CharacterInstallation file.prefixBytes state arguments
      (NativeTextObjects.characterResult text file.prefixBytes state before.cells s.catalog)
      (if accepted .character then NativeTextObjects.characterValueOf (NativeTextObjects.operand file state before ctx s .character (storedReaders file ctx s state before)) else invalidValue.withNoReads))
    (string : NativeObjects.StringInstallation file.prefixBytes state arguments
      (NativeTextObjects.stringResult text file.prefixBytes state before.cells s.catalog)
      (if accepted .string then NativeTextObjects.stringValueOf (NativeTextObjects.operand file state before ctx s .string (storedReaders file ctx s state before)) else NativeText.invalid)) :
    NativeObjects.At (readers file text) file state before ctx s (storedReaders file ctx s state before) s.catalog arguments accepted := by
  let p := arrayDeclarationParts file.prefixBytes state
  refine ⟨scalarObserved stored layout same bound, booleanObserved original stored layout same start bound, ?_, ?_, character, string⟩
  · dsimp only
    intro ready _ pos _ positionBound
    exact rawInteger stored layout same p.first p.after (newNameAllowed_span _ _ _ _ _ ready.1) pos positionBound
  · dsimp only
    intro ready first pos reached positionBound
    have extent := arrayComponentsFirst_extent bound stored.arrays.environment.1.1 stored.subtypes (Or.inr ready) first
    exact rawBoolean original stored layout same p.first p.after pos
      (Nat.le_trans start (Nat.le_trans (Nat.le_of_lt extent.1) reached)) positionBound

end Silver.ScalarFunctions.Initializers.CatalogOperands
