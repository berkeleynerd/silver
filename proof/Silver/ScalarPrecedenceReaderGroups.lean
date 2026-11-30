module

public import Silver.ScalarPrecedenceGroupRuns
public import Silver.ScalarArrayGrammarSyntax
public import Silver.ScalarExpressionAdmission

@[expose] public section

/-! The public parsers use source-length fuel. Every group or subscript child
starts after an opening token, where one fewer unit of fuel still recognizes the
same complete grammar. This closes the grouping proof at the actual readers. -/
namespace Silver.ScalarExpression.Precedence

variable {Mode : Type}

def fullChild (text : Source) (atoms : AtomReader Mode) (mode : Mode) (p : Nat) : Option Parsed :=
  readNested text atoms (text.length + 1) mode true p

def fullPrimary (text : Source) (atoms : AtomReader Mode) (mode : Mode) : Nat → Option Parsed :=
  readPrimary text (atoms text.length (fullChild text atoms) mode) (fullChild text atoms mode)

private theorem opened_span {text p} (present : symbol text p 40 ≠ 0) :
    1 < symbol text p 40 ∧ symbol text p 40 ≤ text.length + 1 := by
  obtain ⟨positive, within, _, after⟩ := symbolAt_iff.mpr ⟨rfl, present⟩
  omega

/-- The public leaf readers only call a nested expression just after an
opening token. Replacing sufficient child fuel preserves every such return. -/
structure LeafCalls (text : Source) (atoms : AtomReader Mode) : Prop where
  bounds : ∀ fuel child, (∀ m, SourceBounds text (fun p v => child m p = some v)) →
    ∀ m, SourceBounds text (fun p v => atoms fuel child m p = some v)
  localCalls : ∀ fuel (left right : Mode → Nat → Option Parsed),
    (∀ m q, 1 < q → q ≤ text.length + 1 → left m q = right m q) →
    ∀ m p, atoms fuel left m p = atoms fuel right m p
  sufficient : ∀ m q, 1 < q → q ≤ text.length + 1 →
    readNested text atoms text.length m true q = fullChild text atoms m q

theorem fullReader_equation {text : Source} {atoms : AtomReader Mode} (leaf : LeafCalls text atoms)
    (m : Mode) (sign : Bool) (p : Nat) :
    readNested text atoms (text.length + 1) m sign p = readExpression text (fullPrimary text atoms m) p sign := by
  let smaller := fun mode q => readNested text atoms text.length mode true q
  change readExpression text (readPrimary text (atoms text.length smaller m) (smaller m)) p sign = _
  have primary : readPrimary text (atoms text.length smaller m) (smaller m) = fullPrimary text atoms m := by
    funext position
    unfold fullPrimary readPrimary
    dsimp only
    split
    · exact leaf.localCalls text.length smaller _ leaf.sufficient m position
    · rename_i present
      have inside := opened_span present
      rw [show smaller m (symbol text position 40) = fullChild text atoms m (symbol text position 40) from
        leaf.sufficient m _ inside.1 inside.2]
  rw [primary]

private theorem enough_after_open {text : Source} (reader : Nat → Nat → Option Parsed)
    (syntaxAt : Nat → Parsed → Prop)
    (sound : ∀ fuel p v, p ≤ text.length + 1 → reader fuel p = some v → syntaxAt p v)
    (complete : ∀ {p v}, syntaxAt p v → ∀ fuel, p ≤ text.length + 1 →
      text.length + 1 - p < fuel → reader fuel p = some v) {p : Nat}
    (later : 1 < p) (bounded : p ≤ text.length + 1) :
    reader text.length p = reader (text.length + 1) p := by
  cases first : reader text.length p with
  | some v => exact (complete (sound _ _ _ bounded first) _ bounded (by omega)).symm
  | none =>
    cases second : reader (text.length + 1) p with
    | none => rfl
    | some v =>
      have present := complete (sound _ _ _ bounded second) text.length bounded (by omega)
      rw [first] at present
      contradiction

def groupedRead (text : Source) (atoms : AtomReader Mode) (mode : Mode)
    (names : Environment) (boundsAt : Integer.Ranges) (p : Nat) (bounded : p ≤ text.length + 1) : Result :=
  let run := openings text p 0 bounded
  let primary := fun i => Native.summarizeIn names boundsAt (fullPrimary text atoms mode i)
  Native.checkedGroupTail text (Native.checkedFactor text primary) (Native.checkedTerm text primary)
    run.additional (Native.summarizeIn names boundsAt (fullChild text atoms mode run.position))

theorem groupedRead_correct {text : Source} {atoms : AtomReader Mode} (leaf : LeafCalls text atoms)
    (mode : Mode) (names : Environment) (boundsAt : Integer.Ranges) (p : Nat) (bounded : p ≤ text.length + 1) :
    groupedRead text atoms mode names boundsAt p bounded =
      Native.closeResult text (Native.summarizeIn names boundsAt (fullChild text atoms mode p)) := by
  have children (m : Mode) : SourceBounds text (fun q v => fullChild text atoms m q = some v) :=
    readNested_bounds leaf.bounds (text.length + 1) m true
  exact Native.grouped_ordinary_read names boundsAt (atoms text.length (fullChild text atoms) mode)
    (fullChild text atoms mode) (fun q _ => fullReader_equation leaf mode true q)
    (readPrimary_bounds (leaf.bounds text.length _ children mode) (children mode)) (children mode) p bounded

theorem scalarLeafCalls (text : Source) (names : Environment) (maskFirst maskAfter : Nat) :
    LeafCalls (Mode := Unit) text (fun _ _ _ p => atom text p names maskFirst maskAfter false) where
  bounds := fun _ _ _ _ _ _ b h => atom_bounds b h
  localCalls := fun _ _ _ _ _ _ => rfl
  sufficient := by
    intro _ p later bounded
    exact enough_after_open (fun f q => parseFuel f text q names maskFirst maskAfter true)
      (SyntaxAt text names maskFirst maskAfter true) (fun _ _ _ b h => parseFuel_sound b h)
      (fun h => parseFuel_complete h) later bounded

theorem metadataLeafCalls (text : Source) (names : Environment) (arrays : ArrayBindings.Metadata)
    (maskFirst maskAfter : Nat) : LeafCalls (Mode := Unit) text
      (fun f _ _ p => arrayAtom f text p names arrays maskFirst maskAfter false) where
  bounds := fun _ _ _ _ _ _ b h => arrayAtom_syntax_bounds b (arrayAtom_sound b h)
  localCalls := fun _ _ _ _ _ _ => rfl
  sufficient := by
    intro _ p later bounded
    exact enough_after_open (fun f q => parseArraysFuel f text q names arrays maskFirst maskAfter true)
      (ArraysSyntaxAt text names arrays maskFirst maskAfter true) (fun _ _ _ b h => parseArraysFuel_sound b h)
      (fun h => parseArraysFuel_complete h) later bounded

theorem tableLeafCalls (text : Source) (names : Environment) (arrays : ArrayBindings.Table)
    (maskFirst maskAfter : Nat) : LeafCalls text (fun _ => ArrayGrammar.tableAtom text names arrays maskFirst maskAfter) where
  bounds := fun _ _ children => ArrayGrammar.tableAtom_bounds children
  localCalls := by
    intro _ left right agree mode p
    unfold ArrayGrammar.tableAtom
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · split
            · rfl
            · rename_i found
              have inside := opened_span found
              rw [agree .noElements _ inside.1 inside.2]
  sufficient := by
    intro mode p later bounded
    exact enough_after_open (fun f q => ArrayGrammar.parseFuel f text q names arrays maskFirst maskAfter true mode)
      (ArrayGrammar.SourceAt text names arrays maskFirst maskAfter mode true) (fun _ _ _ b h => ArrayGrammar.parseFuel_source b h)
      (fun h => ArrayGrammar.SourceAt.parse h) later bounded

theorem scalar_grouped_read (text : Source) (names : Environment) (maskFirst maskAfter p : Nat) (bounded : p ≤ text.length + 1) :
    groupedRead (Mode := Unit) text (fun _ _ _ i => atom text i names maskFirst maskAfter false) () names (ranges names) p bounded =
      Native.closeResult text (summarize names (parseFuel (text.length + 1) text p names maskFirst maskAfter true)) := by
  rw [Native.scalar_summary]
  exact groupedRead_correct (scalarLeafCalls text names maskFirst maskAfter) () names _ p bounded

theorem metadata_grouped_read (text : Source) (names : Environment) (arrays : ArrayBindings.Metadata)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (maskFirst maskAfter p : Nat) (bounded : p ≤ text.length + 1) :
    groupedRead (Mode := Unit) text (fun f _ _ i => arrayAtom f text i names arrays maskFirst maskAfter false)
      () names (ArrayBindings.integerRanges arrays initials elaborating (ranges names)) p bounded =
      Native.closeResult text (summarizeArrays names arrays initials elaborating
        (parseArraysFuel (text.length + 1) text p names arrays maskFirst maskAfter true)) := by
  rw [Native.metadata_summary]
  exact groupedRead_correct (metadataLeafCalls text names arrays maskFirst maskAfter) () names _ p bounded

theorem table_grouped_read (text : Source) (names : Environment) (arrays : ArrayBindings.Table)
    (initials : ArrayBindings.Initials) (elaborating : Bool) (mode : ArrayReadMode)
    (maskFirst maskAfter p : Nat) (bounded : p ≤ text.length + 1) :
    groupedRead text (fun _ => ArrayGrammar.tableAtom text names arrays maskFirst maskAfter) mode names
      (ArrayBindings.viewRanges arrays.items initials elaborating (ranges names)) p bounded =
      Native.closeResult text (ArrayGrammar.summarize names arrays initials elaborating
        (ArrayGrammar.parseFuel (text.length + 1) text p names arrays maskFirst maskAfter true mode)) := by
  rw [Native.table_summary]
  exact groupedRead_correct (tableLeafCalls text names arrays maskFirst maskAfter) mode names _ p bounded

end Silver.ScalarExpression.Precedence
