module

public import Silver.ScalarArrayAttributeSyntax
public import Silver.ScalarArrayGrammarRecognition
public import Silver.ScalarExpressionRecognition

@[expose] public section

/-! Source productions for the full-table expression reader. The subscript
keeps the same visible type names and disables component reads. Attribute
prefixes and designators retain their source spans and declaration identity. -/
namespace Silver.ScalarExpression.ArrayGrammar

def OrdinaryAbsent (text : Source) (names : Environment) (maskFirst maskAfter : Nat)
    (allowSign : Bool) (position : Nat) : Prop :=
  ¬ ∃ value, AtomAt text names maskFirst maskAfter allowSign position value

private theorem ordinaryAbsent_iff {text names maskFirst maskAfter allowSign position}
    (bounded : position ≤ text.length + 1) : OrdinaryAbsent text names maskFirst maskAfter allowSign position ↔
      atom text position names maskFirst maskAfter allowSign = none := by
  constructor
  · intro absent
    cases parsed : atom text position names maskFirst maskAfter allowSign with
    | none => rfl
    | some value => exact False.elim (absent ⟨value, atom_sound bounded parsed⟩)
  · intro absent ⟨value, reading⟩
    rw [atom_complete bounded reading] at absent
    cases absent

inductive TableAtomAt (text : Source) (names : Environment) (arrays : ArrayBindings.Table)
    (maskFirst maskAfter : Nat) (Child : ArrayReadMode → Nat → Parsed → Prop) : ArrayReadMode → Nat → Parsed → Prop
  | ordinary {mode position value} :
      skip text position ≠ 0 → skip text position ≤ text.length →
      AtomAt text names maskFirst maskAfter false (skip text position) value →
      TableAtomAt text names arrays maskFirst maskAfter Child mode position value
  | shape {mode position} {query : ArrayAttributes.ParsedQuery} :
      skip text position ≠ 0 → skip text position ≤ text.length →
      OrdinaryAbsent text names maskFirst maskAfter false (skip text position) →
      ArrayAttributes.At text names arrays position maskFirst maskAfter false query →
      TableAtomAt text names arrays maskFirst maskAfter Child mode position
        ⟨query.after, .literal (query.query.bounds query.shape).lower⟩
  | indexed {mode position bytes after target opened closed index} :
      skip text position ≠ 0 → skip text position ≤ text.length →
      OrdinaryAbsent text names maskFirst maskAfter false (skip text position) →
      ¬ Sign (Cursor.byteAt text (skip text position)) → NoIntegerAt text (skip text position) →
      Named.IdentifierAt text (skip text position) bytes after →
      lookup text names (skip text position) after = 0 →
      ¬ (maskFirst ≠ 0 ∧ Named.equalName text maskFirst maskAfter (skip text position) after = true) →
      ArrayBindings.lookup text arrays.items (skip text position) after = target → target ≠ 0 →
      (ArrayBindings.binding arrays.items target).isBoolean = false → mode ≠ .noElements →
      (mode = .mutableElements → (ArrayBindings.binding arrays.items target).mutable = true) →
      SymbolAt text after 40 opened → Child .noElements opened index →
      SymbolAt text index.after 41 closed → skip text position < closed →
      TableAtomAt text names arrays maskFirst maskAfter Child mode position
        ⟨closed, .indexed (ArrayBindings.binding arrays.items target).viewDescriptor index.expression⟩

def SourceAt (text : Source) (names : Environment) (arrays : ArrayBindings.Table)
    (maskFirst maskAfter : Nat) (mode : ArrayReadMode) (allowSign : Bool) (position : Nat) (value : Parsed) : Prop :=
  ∃ depth, Precedence.nestedDepth text (TableAtomAt text names arrays maskFirst maskAfter) depth mode allowSign position value

private theorem tableAtom_sound {text : Source} {names : Environment} {arrays : ArrayBindings.Table}
    {maskFirst maskAfter : Nat} {child : ArrayReadMode → Nat → Option Parsed}
    {Child : ArrayReadMode → Nat → Parsed → Prop}
    (children : ∀ mode, Precedence.ReaderSound text (child mode) (Child mode)) (mode : ArrayReadMode) :
    Precedence.ReaderSound text (tableAtom text names arrays maskFirst maskAfter child mode)
      (TableAtomAt text names arrays maskFirst maskAfter Child mode) := by
  intro position value bound found
  have first := skip_bounds text position bound
  unfold tableAtom at found
  dsimp only at found
  split at found
  · cases found
  · rename_i valid
    split at found
    · exact .ordinary (by omega) (by omega) (atom_sound first.2 found)
    · rename_i absent
      have ordinary := (ordinaryAbsent_iff first.2).mpr (Option.not_isSome_iff_eq_none.mp absent)
      split at found
      · unfold attributeAtom at found
        obtain ⟨query, queryRead, same⟩ := Option.bind_eq_some_iff.mp found
        cases same
        rw [ArrayAttributes.parse_skipped] at queryRead
        exact .shape (by omega) (by omega) ordinary (ArrayAttributes.at_iff.mpr queryRead)
      · split at found
        · cases found
        · rename_i allowed
          simp only [not_or] at allowed
          obtain ⟨modeGood, mutableGood, nameGood, targetGood, integerKind, scalar, plus, minus, number, unmasked⟩ := allowed
          split at found
          · cases found
          · rename_i opening
            obtain ⟨index, indexRead, found⟩ := Option.bind_eq_some_iff.mp found
            split at found
            · cases found
            · rename_i closed
              cases found
              have nonzero : skip text position ≠ 0 := by omega
              have identifier : ∃ bytes, Named.IdentifierAt text (skip text position) bytes
                  (nameAfter text (skip text position)) := by
                simp only [nameAfter, nonzero, ↓reduceIte] at nameGood ⊢
                exact Named.identifierEnd_sound _ _ nameGood
              obtain ⟨bytes, spelling⟩ := identifier
              have namedBounds := Named.identifier_bounds spelling
              have openBounds := symbol_bounds namedBounds.2.2.2 opening
              exact .indexed nonzero (by omega) ordinary (fun sign => sign.elim plus minus)
                ((noInteger_iff _ _ first.2).mpr (Classical.not_not.mp number)) spelling
                (Classical.not_not.mp scalar) unmasked rfl targetGood (Bool.eq_false_iff.mpr integerKind)
                modeGood (fun limited => Bool.of_not_eq_false (fun immutable => mutableGood ⟨limited, immutable⟩))
                (symbolAt_iff.mpr ⟨rfl, opening⟩) (children .noElements _ _ openBounds.2 indexRead)
                (symbolAt_iff.mpr ⟨rfl, by omega⟩) (by omega)

private theorem tableAtom_source_bounds {text : Source} {names : Environment} {arrays : ArrayBindings.Table}
    {maskFirst maskAfter : Nat} {Child : ArrayReadMode → Nat → Parsed → Prop}
    (children : ∀ mode, Precedence.SourceBounds text (Child mode)) (mode : ArrayReadMode) :
    Precedence.SourceBounds text (TableAtomAt text names arrays maskFirst maskAfter Child mode) := by
  intro position value bound source
  have first := skip_bounds text position bound
  cases source with
  | ordinary _ _ atom =>
    have span := atom_bounds first.2 (atom_complete first.2 atom)
    exact ⟨Nat.lt_of_le_of_lt first.1 span.1, span.2⟩
  | shape _ _ _ querySource =>
    exact ArrayAttributes.parse_bounds bound (ArrayAttributes.at_iff.mp querySource)
  | indexed nonzero within _ _ _ spelling _ _ _ _ _ _ _ opening child closing later =>
    have name := Named.identifier_bounds spelling
    have opened := symbolAt_iff.mp opening
    have openBounds := symbol_bounds name.2.2.2 (opened.1.symm ▸ opened.2)
    rw [opened.1] at openBounds
    have index := children .noElements _ _ openBounds.2 child
    have closed := symbolAt_iff.mp closing
    have closeBounds := symbol_bounds index.2 (closed.1.symm ▸ closed.2)
    rw [closed.1] at closeBounds
    exact ⟨by dsimp only; omega, closeBounds.2⟩

private theorem tableAtom_complete {text : Source} {names : Environment} {arrays : ArrayBindings.Table}
    {maskFirst maskAfter lower : Nat} {child : ArrayReadMode → Nat → Option Parsed}
    {Child : ArrayReadMode → Nat → Parsed → Prop}
    (children : ∀ mode, Precedence.ReaderComplete text (lower + 1) (child mode) (Child mode)) (mode : ArrayReadMode) :
    Precedence.ReaderComplete text lower (tableAtom text names arrays maskFirst maskAfter child mode)
      (TableAtomAt text names arrays maskFirst maskAfter Child mode) := by
  intro position value initial bound source
  cases source with
  | @ordinary value nonzero within atom =>
    have first := skip_bounds text position bound
    unfold tableAtom
    dsimp only
    simp only [nonzero, Nat.not_lt.mpr within, false_or, ↓reduceIte]
    simp only [atom_complete first.2 atom, Option.isSome_some, ↓reduceIte]
  | @shape query nonzero within absent reading =>
    have ordinary := (ordinaryAbsent_iff (skip_bounds text position bound).2).mp absent
    have parsed := ArrayAttributes.at_iff.mp reading
    simp [tableAtom, nonzero, Nat.not_lt.mpr within, ordinary, reading.apostrophe,
      attributeAtom, ArrayAttributes.parse_skipped, parsed]
  | @indexed bytes after target opened closed index nonzero within absent notSign noNumber spelling scalar unmasked lookupTarget present integerKind enabled mutableGood opening child closing later =>
    have first := skip_bounds text position bound
    have ordinary := (ordinaryAbsent_iff first.2).mp absent
    have nameEq : nameAfter text (skip text position) = after := by
      simp only [nameAfter, nonzero, ↓reduceIte, Named.identifierEnd_complete spelling]
    have nameBounds := Named.identifier_bounds spelling
    have openEq := symbolAt_iff.mp opening
    have opens := symbol_bounds nameBounds.2.2.2 (openEq.1.symm ▸ openEq.2)
    rw [openEq.1] at opens
    have indexEq := children .noElements _ _ (by omega) opens.2 child
    have closeEq := symbolAt_iff.mp closing
    have noTick : symbol text after 39 = 0 := by
      simp [symbol, opening.1, Nat.not_lt.mpr opening.2.1, opening.2.2.1]
    have permitted : ¬ (mode = .mutableElements ∧ (ArrayBindings.binding arrays.items target).mutable = false) := by
      rintro ⟨limited, immutable⟩
      rw [mutableGood limited] at immutable
      cases immutable
    have numberEq := (noInteger_iff _ _ first.2).mp noNumber
    unfold Sign at notSign
    simp [tableAtom, nonzero, Nat.not_lt.mpr within, ordinary, nameEq, noTick,
      enabled, lookupTarget, permitted, present, integerKind, scalar, notSign, numberEq,
      unmasked, show after ≠ 0 by omega, openEq.1, openEq.2, indexEq, closeEq.1, Nat.not_le.mpr later]

theorem parseFuel_source {fuel : Nat} {text : Source} {position maskFirst maskAfter : Nat}
    {names : Environment} {arrays : ArrayBindings.Table} {mode : ArrayReadMode} {allowSign : Bool} {value : Parsed}
    (bound : position ≤ text.length + 1)
    (found : parseFuel fuel text position names arrays maskFirst maskAfter allowSign mode = some value) :
    SourceAt text names arrays maskFirst maskAfter mode allowSign position value :=
  ⟨fuel, Precedence.readNested_depth (fun _ _ _ children => tableAtom_sound children)
    fuel mode allowSign _ _ bound found⟩

theorem SourceAt.bounds {text : Source} {names : Environment} {arrays : ArrayBindings.Table} {position maskFirst maskAfter : Nat}
    {mode : ArrayReadMode} {allowSign : Bool} {value : Parsed} (bound : position ≤ text.length + 1)
    (parsed : SourceAt text names arrays maskFirst maskAfter mode allowSign position value) :
    0 < position ∧ position < value.after ∧ value.after ≤ text.length + 1 := by
  obtain ⟨depth, reading⟩ := parsed
  exact ⟨Precedence.nestedDepth_start reading, Precedence.nestedDepth_bounds
    (fun _ children => tableAtom_source_bounds children) depth mode allowSign _ _ bound reading⟩

theorem SourceAt.parse {text : Source} {names : Environment} {arrays : ArrayBindings.Table} {position maskFirst maskAfter : Nat}
    {mode : ArrayReadMode} {allowSign : Bool} {value : Parsed} (parsed : SourceAt text names arrays maskFirst maskAfter mode allowSign position value)
    (fuel : Nat) (bound : position ≤ text.length + 1) (enough : text.length + 1 - position < fuel) :
    parseFuel fuel text position names arrays maskFirst maskAfter allowSign mode = some value := by
  obtain ⟨depth, reading⟩ := parsed
  exact Precedence.nestedDepth_complete (fun _ children => tableAtom_source_bounds children)
    (fun _ _ _ _ _ children => tableAtom_complete children) reading fuel bound enough

theorem At.source {text names position expression result maskFirst maskAfter allowSign arrays initials elaborating mode}
    (reading : At text names position expression result maskFirst maskAfter allowSign arrays initials elaborating mode) :
    SourceAt text names arrays maskFirst maskAfter mode allowSign position ⟨result.after, expression⟩ :=
  parseFuel_source reading.positionBound reading.grammar

theorem SourceAt.canonical {text names arrays maskFirst maskAfter mode allowSign position value}
    (reading : SourceAt text names arrays maskFirst maskAfter mode allowSign position value)
    (bounded : position ≤ text.length + 1) :
    parseFuel (text.length + 1) text position names arrays maskFirst maskAfter allowSign mode = some value :=
  reading.parse _ bounded (by have positive := reading.bounds bounded; omega)

end Silver.ScalarExpression.ArrayGrammar
