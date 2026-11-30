module

public import Silver.ScalarCallMixedDomains

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open PackageBindings
open ScalarExpression (ArrayReadMode symbol SymbolAt symbolAt_iff)

theorem Grammar.absent {text : Source} (g : Grammar text α) {p} (bounded : p ≤ text.length + 1) :
    g.read p = none ↔ ¬ ∃ v, g.At p v := by
  constructor
  · rintro none ⟨v, source⟩
    rw [(g.recognizes bounded).mpr source] at none
    contradiction
  · intro missing
    cases found : g.read p with
    | none => rfl
    | some v => exact False.elim (missing ⟨_, (g.recognizes bounded).mp found⟩)

def extraMask (text : Source) (mask : NameSpan) (p : Nat) : Bool :=
  QualifiedNames.masked text (QualifiedNames.read text p) mask.first mask.after

def unmasked {text : Source} (mask : NameSpan) (g : Grammar text α) : Grammar text α where
  read := fun p => if extraMask text mask p then none else g.read p
  At := fun p v => extraMask text mask p = false ∧ g.At p v
  recognizes := by
    intro p v bounded
    cases found : extraMask text mask p <;> simp [g.recognizes bounded]
  bounds := fun bounded source => g.bounds bounded source.2

theorem unmasked_original {file : OriginalFile} {caller embed mask} {g : Grammar file.prefixBytes α}
    (source : g.Original caller embed) : (unmasked mask g).Original caller embed :=
  fun first bound reading => source first bound reading.2

def arrayIndex (text : Source) (arrays : ArrayBindings.Table) (ref : QualifiedNames.Reference) : Nat :=
  ArrayBindings.lookup text arrays.items ref.first ref.after

def arrayAllowed (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask contextMask : NameSpan) (mode : ArrayReadMode) (ref : QualifiedNames.Reference) (boolean : Bool := false) : Prop :=
  let index := arrayIndex text arrays ref
  let item := ArrayBindings.binding arrays.items index
  ref.after ≠ 0 ∧ ref.qualifierFirst = 0 ∧ ScalarExpression.lookup text names ref.first ref.after = 0 ∧
    QualifiedNames.masked text ref mask.first mask.after = false ∧
    QualifiedNames.masked text ref contextMask.first contextMask.after = false ∧
    index ≠ 0 ∧ item.isBoolean = boolean ∧ mode ≠ .noElements ∧ (mode = .mutableElements → item.mutable = true)

instance (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask contextMask : NameSpan) (mode : ArrayReadMode) (ref : QualifiedNames.Reference) (boolean : Bool) :
    Decidable (arrayAllowed text names arrays mask contextMask mode ref boolean) := by unfold arrayAllowed; infer_instance

structure ArrayHead where
  opened : Nat
  item : ArrayBindings.Binding

def ArrayHeadAt (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask contextMask : NameSpan) (mode : ArrayReadMode) (p : Nat) (head : ArrayHead) (boolean : Bool := false) : Prop :=
  ∃ ref, QualifiedNames.At text p ref ∧ arrayAllowed text names arrays mask contextMask mode ref boolean ∧
    SymbolAt text ref.after 40 head.opened ∧
    head.item = ArrayBindings.binding arrays.items (arrayIndex text arrays ref)

def readArrayHead (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask contextMask : NameSpan) (mode : ArrayReadMode) (p : Nat) (boolean : Bool := false) : Option ArrayHead :=
  let ref := QualifiedNames.read text p
  let opened := symbol text ref.after 40
  if arrayAllowed text names arrays mask contextMask mode ref boolean ∧ opened ≠ 0
    then some ⟨opened, ArrayBindings.binding arrays.items (arrayIndex text arrays ref)⟩
    else none

theorem readArrayHead_iff {text names arrays mask contextMask mode p head boolean} :
    readArrayHead text names arrays mask contextMask mode p boolean = some head ↔
      ArrayHeadAt text names arrays mask contextMask mode p head boolean := by
  constructor
  · intro found
    unfold readArrayHead at found
    dsimp only at found
    split at found
    · rename_i selected
      cases found
      exact ⟨_, QualifiedNames.read_sound _ _ selected.1.1, selected.1, symbolAt_iff.mpr ⟨rfl, selected.2⟩, rfl⟩
    · contradiction
  · rintro ⟨ref, source, allowed, opened, descriptor⟩
    obtain ⟨spelling, present⟩ := symbolAt_iff.mp opened
    cases head with
    | mk opened array =>
      dsimp only at spelling present descriptor
      subst array
      simp [readArrayHead, QualifiedNames.read_complete source, spelling, allowed, present]

theorem ArrayHeadAt.extent {text names arrays mask contextMask mode p head boolean} (bounded : p ≤ List.length text + 1)
    (original : ArrayHeadAt text names arrays mask contextMask mode p head boolean) :
    p < head.opened ∧ head.opened ≤ text.length + 1 := by
  obtain ⟨ref, source, selected, opening, _⟩ := original
  have name := QualifiedNames.read_success text p bounded (by rw [QualifiedNames.read_complete source]; exact selected.1)
  rw [QualifiedNames.read_complete source] at name
  have mark := symbol_extent name.2.2.2 opening
  exact ⟨Nat.lt_trans name.2.2.1 mark.1, mark.2⟩

structure Component (α : Type) where
  boolean : Bool
  apply : ArrayBindings.Binding → IntegerOperand → α

def integerComponent : Component IntegerOperand := ⟨false, fun item => .indexed item.viewDescriptor⟩
def booleanComponent : Component BooleanOperand := ⟨true, fun item => .indexed item.booleanDescriptor⟩

inductive ElementAt {text : Source} (component : Component α) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask contextMask : NameSpan) (mode : ArrayReadMode) (leaf : Grammar text α) (subscript : Grammar text IntegerOperand)
    (p : Nat) : Parsed α → Prop
  | leaf {v} : leaf.At p v → ElementAt component names arrays mask contextMask mode leaf subscript p v
  | indexed {head idx closed} : (¬ ∃ v, leaf.At p v) → ArrayHeadAt text names arrays mask contextMask mode p head component.boolean →
      subscript.At head.opened idx → SymbolAt text idx.after 41 closed →
      ElementAt component names arrays mask contextMask mode leaf subscript p (idx.unary (component.apply head.item) closed)

def elementsOf {text : Source} (component : Component α) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask contextMask : NameSpan) (mode : ArrayReadMode) (leaf : Grammar text α) (subscript : Grammar text IntegerOperand) :
    Grammar text α where
  read := fun p =>
    match leaf.read p with
    | some v => some v
    | none => do
      let head ← readArrayHead text names arrays mask contextMask mode p component.boolean
      let idx ← subscript.read head.opened
      let closed := symbol text idx.after 41
      if closed = 0 then none else some (idx.unary (component.apply head.item) closed)
  At := ElementAt component names arrays mask contextMask mode leaf subscript
  recognizes := by
    intro p v bounded
    constructor
    · intro parsed
      split at parsed
      · cases parsed
        exact .leaf ((leaf.recognizes bounded).mp (by assumption))
      · rename_i noLeaf
        obtain ⟨head, found, parsed⟩ := Option.bind_eq_some_iff.mp parsed
        obtain ⟨idx, inside, parsed⟩ := Option.bind_eq_some_iff.mp parsed
        dsimp only at parsed
        split at parsed
        · contradiction
        · cases parsed
          have original := readArrayHead_iff.mp found
          exact .indexed ((leaf.absent bounded).mp noLeaf) original ((subscript.recognizes (original.extent bounded).2).mp inside)
            (symbolAt_iff.mpr ⟨rfl, by assumption⟩)
    · intro original
      cases original with
      | leaf source => simp only [(leaf.recognizes bounded).mpr source]
      | indexed absent header inside closeAt =>
        obtain ⟨closed, present⟩ := symbolAt_iff.mp closeAt
        simp only [(leaf.absent bounded).mpr absent, readArrayHead_iff.mpr header, Bind.bind, Option.bind,
          (subscript.recognizes (header.extent bounded).2).mpr inside, closed, present, ↓reduceIte]
  bounds := by
    intro p v bounded original
    cases original with
    | leaf source => exact leaf.bounds bounded source
    | indexed _ header inside closeAt =>
      have head := header.extent bounded
      have idx := subscript.bounds head.2 inside
      have closed := symbol_extent idx.2 closeAt
      exact ⟨Nat.lt_trans head.1 (Nat.lt_trans idx.1 closed.1), closed.2⟩

theorem elementsOf_original {file : OriginalFile} {caller names arrays mask contextMask mode}
    {leaf : Grammar file.prefixBytes α} {subscript : Grammar file.prefixBytes IntegerOperand}
    {component : Component α} {embed : α → ExpressionActual} (base : leaf.Original (file := file) caller embed)
    (child : subscript.Original (file := file) caller ExpressionActual.integer)
    (visible : ∀ {p head}, ArrayHeadAt file.prefixBytes names arrays mask contextMask mode p head component.boolean →
      ∀ idx, (embed (component.apply head.item idx)).Readable caller)
    (calls : ∀ item idx key, key ∈ (embed (component.apply item idx)).calls → key ∈ idx.calls) :
    (elementsOf component names arrays mask contextMask mode leaf subscript).Original (file := file) caller embed := by
  intro p v started bounded source
  cases source with
  | leaf original => exact base started bounded original
  | indexed _ head inside closeAt =>
    have first := head.extent bounded
    have idx := subscript.bounds first.2 inside
    have last := symbol_extent idx.2 closeAt
    exact unary_facts (child (by omega) first.2 inside) (Nat.le_of_lt first.1) (Nat.le_of_lt last.1) (fun _ => visible head _) (calls _ _)

theorem elementsOf_include {text : Source} {component : Component α} {names arrays mask contextMask mode lower leaf} {a b : Grammar text IntegerOperand}
    (child : a.IncludesFrom b (lower + 1)) :
    (elementsOf component names arrays mask contextMask mode leaf a).IncludesFrom (elementsOf component names arrays mask contextMask mode leaf b) lower := by
  intro p v start bounded source
  cases source with
  | leaf original => exact .leaf original
  | indexed absent head idx closed =>
    have first := head.extent bounded
    exact .indexed absent head (child (by omega) first.2 idx) closed

abbrev elements {text : Source} := @elementsOf IntegerOperand text integerComponent

theorem elements_original {file : OriginalFile} {caller names arrays mask contextMask mode leaf subscript}
    (base : leaf.Original caller ExpressionActual.integer) (child : subscript.Original (file := file) caller ExpressionActual.integer) :
    (elements (text := file.prefixBytes) names arrays mask contextMask mode leaf subscript).Original caller ExpressionActual.integer := by
  intro p v first bounded original
  exact elementsOf_original (component := integerComponent) base child (fun _ _ => trivial) (fun _ _ _ h => h) first bounded original

theorem elements_include {text : Source} {names arrays mask contextMask mode lower leaf} {a b : Grammar text IntegerOperand}
    (child : a.IncludesFrom b (lower + 1)) :
    (elements names arrays mask contextMask mode leaf a).IncludesFrom (elements names arrays mask contextMask mode leaf b) lower := by
  intro p v first bounded original
  exact elementsOf_include child first bounded original

end Silver.ScalarFunctions.Occurrence.Mixed
