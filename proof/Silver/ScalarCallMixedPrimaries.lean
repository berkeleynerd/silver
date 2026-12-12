module

public import Silver.ScalarCallMixedSigned
public import Silver.ScalarInitializerFlatSelection

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open PackageBindings

def ScalarTerm : FunctionBindings.ScalarKind → Type
  | .integer => IntegerOperand
  | .boolean => BooleanOperand

def embedScalar : (kind : FunctionBindings.ScalarKind) → ScalarTerm kind → ExpressionActual
  | .integer => .integer
  | .boolean => .boolean

def keyTerm : (kind : FunctionBindings.ScalarKind) → Key → ScalarTerm kind
  | .integer => IntegerOperand.call
  | .boolean => BooleanOperand.call

def callResult (file : OriginalFile) (p : Nat) (kind : FunctionBindings.ScalarKind)
    (call : WrittenCall ReadExpression) : Parsed (ScalarTerm kind) :=
  let entry := call.entry file p kind ReadExpression.term
  ⟨call.args.after, ⟨keyTerm kind entry.key, entry :: call.nested⟩⟩

theorem callResult_input (file : OriginalFile) (p : Nat) (kind : FunctionBindings.ScalarKind) (call : WrittenCall ReadExpression) :
    (callResult file p kind call).input (embedScalar kind) = call.asInput file p kind := by
  cases kind <;> rfl

theorem visible_iff {file : OriginalFile} {ctx catalog mask p} (bounded : p ≤ file.prefixBytes.length + 1) :
    (Visibility.readHead file.text ctx catalog mask p).isSome = true ↔
      ∃ callee after, Visibility.HeadAt file.text ctx catalog mask p callee after := by
  constructor
  · intro visible
    obtain ⟨⟨callee, after⟩, found⟩ := Option.isSome_iff_exists.mp visible
    exact ⟨callee, after, (Visibility.readHead_iff bounded).mp found⟩
  · rintro ⟨callee, after, original⟩
    exact Option.isSome_iff_exists.mpr ⟨_, (Visibility.readHead_iff bounded).mpr original⟩

/-- The integer atom selects its call arm from the spelling and the reached
tables, before attempting to resolve the callable header. -/
def integerCallGuard (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (names : ScalarExpression.Environment) (p : Nat) : Bool :=
  let text := file.prefixBytes
  let first := ScalarExpression.skip text p
  let ref := ScalarExpression.readReference text first
  let head := if ref.qualifierFirst = 0 then Visibility.member ref else Visibility.qualifier ref
  let hidden := sameName file.text mask head || sameName file.text ⟨ctx.maskFirst, ctx.maskAfter⟩ head
  let index := ScalarExpression.lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  let target := if ref.qualifierFirst = 0 then ArrayBindings.lookup text ctx.arrayTable.items ref.first ref.after else 0
  decide (¬ (first = 0 ∨ first > text.length) ∧ (ScalarLiteral.read text first).after = 0 ∧
    ref.after ≠ 0 ∧ hidden = false ∧ index = 0 ∧ catalog.role ≠ .noUserCalls ∧
    (ref.qualifierFirst ≠ 0 ∨ (target = 0 ∧ ScalarExpression.symbol text ref.after 39 = 0)))

open ScalarExpression.Native.OutputReader in
theorem integerCallGuard_iff_physical (file : OriginalFile) (f : AtomSource.Frame) (p : Nat) (mode : ScalarExpression.ArrayReadMode)
    (tables : f.catalog.role ≠ .noUserCalls → f.arrays.items = f.execContext.arrayTable.items) :
    integerCallGuard file f.execContext f.catalog ⟨f.maskFirst, f.maskAfter⟩ f.names p = true ↔
      AtomSource.selected f file.prefixBytes p mode = .call := by
  by_cases inactive : f.catalog.role = .noUserCalls
  · constructor
    · intro selected
      unfold integerCallGuard at selected
      exact False.elim ((of_decide_eq_true selected).2.2.2.2.2.1 inactive)
    · intro selected
      exact False.elim ((AtomSource.selected_call selected).2.1 inactive)
  let l := AtomSource.physicalLocals f file.prefixBytes p
  have here : AtomSource.physicalLocals f file.prefixBytes p = l := rfl
  simp only [integerCallGuard, ← tables inactive, decide_eq_true_eq]
  change (¬ (l.first = 0 ∨ l.first > file.prefixBytes.length) ∧ (ScalarLiteral.read file.prefixBytes l.first).after = 0 ∧
    l.reference.after ≠ 0 ∧ AtomSource.masks f file.prefixBytes l.reference = false ∧
    l.index = 0 ∧ AtomSource.userCandidate f file.prefixBytes l) ↔ _
  constructor
  · rintro ⟨inside, numeral, named, clear, unbound, eligible⟩
    simp only [AtomSource.selected, here,
      inside, numeral, named, clear, unbound, eligible, ne_eq, not_true_eq_false, Bool.false_eq_true, ↓reduceIte]
  · intro call
    obtain ⟨unbound, eligible⟩ := AtomSource.selected_call call
    simp only [AtomSource.selected, here] at call
    split at call
    · contradiction
    rename_i inside
    split at call
    · contradiction
    rename_i numeral
    split at call
    · contradiction
    rename_i named
    split at call
    · contradiction
    rename_i clear
    exact ⟨inside, by simpa using numeral, named, Bool.eq_false_iff.mpr clear, unbound, eligible⟩

open ScalarExpression.Native.OutputReader in
/-- In every actual reader frame satisfying the native table identity, the
grammar's call branch evaluates the user-call arm with that frame's arguments. -/
theorem selected_physical_call (user array) (file : OriginalFile) (f : AtomSource.Frame) (p : Nat)
    (mode : ScalarExpression.ArrayReadMode) (tables : f.catalog.role ≠ .noUserCalls → f.arrays.items = f.execContext.arrayTable.items)
    (selected : integerCallGuard file f.execContext f.catalog ⟨f.maskFirst, f.maskAfter⟩ f.names p = true) :
    AtomSource.evaluate (AtomSource.modelCalls user array) f file.prefixBytes p mode =
      user file.prefixBytes f.execContext p f.facts f.catalog .integer ⟨f.maskFirst, f.maskAfter⟩ mode f.watch f.initials := by
  rw [AtomSource.evaluate_selected, (integerCallGuard_iff_physical file f p mode tables).mp selected]
  rfl

inductive PrimaryAt (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (selectCall : Nat → Bool) (child : InputGrammar file.prefixBytes ReadExpression)
    (kind : FunctionBindings.ScalarKind) (leaf : Grammar file.prefixBytes (ScalarTerm kind)) (p : Nat) :
    Parsed (ScalarTerm kind) → Prop
  | leaf {input} : selectCall p = false → leaf.At p input →
      PrimaryAt file ctx catalog mask selectCall child kind leaf p input
  | call {original} : selectCall p = true → WrittenCallAt file.text ctx catalog mask child p kind original →
      PrimaryAt file ctx catalog mask selectCall child kind leaf p (callResult file p kind original)

def primaries (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (selectCall : Nat → Bool) (child : InputGrammar file.prefixBytes ReadExpression)
    (kind : FunctionBindings.ScalarKind) (leaf : Grammar file.prefixBytes (ScalarTerm kind)) :
    Grammar file.prefixBytes (ScalarTerm kind) where
  read := fun p =>
    if selectCall p then
      (readWrittenCall file.text ctx catalog mask child.read p kind).map (callResult file p kind)
    else leaf.read p
  At := PrimaryAt file ctx catalog mask selectCall child kind leaf
  recognizes := by
    intro p value bounded
    constructor
    · intro parsed
      split at parsed
      · rename_i selected
        obtain ⟨original, source, rfl⟩ := Option.map_eq_some_iff.mp parsed
        exact .call selected ((readWrittenCall_iff bounded).mp source)
      · rename_i unselected
        exact .leaf (Bool.eq_false_iff.mpr unselected) ((leaf.recognizes bounded).mp parsed)
    · intro source
      cases source with
      | leaf unselected original => simpa only [unselected, Bool.false_eq_true, ↓reduceIte] using (leaf.recognizes bounded).mpr original
      | call selected original =>
        simp only [selected, ↓reduceIte, (readWrittenCall_iff bounded).mpr original, Option.map_some]
  bounds := by
    intro p input bounded source
    cases source with
    | leaf _ original => exact leaf.bounds bounded original
    | call _ original => exact original.bounds bounded

/-- A selected call that fails its signature or arguments rejects at this cursor. -/
theorem selected_call_rejects {file : OriginalFile} {ctx catalog mask selectCall child kind leaf p}
    (selected : selectCall p = true) (rejected : readWrittenCall file.text ctx catalog mask child.read p kind = none) :
    (primaries file ctx catalog mask selectCall child kind leaf).read p = none := by
  simp only [primaries, selected, ↓reduceIte, rejected, Option.map_none]

/-- Even if the callable resolver finds a header, a qualified scalar row with
the same spelling takes the object production for every reached grammar. -/
theorem scalar_before_visible_call {file : OriginalFile} {ctx catalog mask names child leaf p callee after}
    (bounded : p ≤ file.prefixBytes.length + 1) (visible : Visibility.HeadAt file.text ctx catalog mask p callee after)
    (bound : let r := ScalarExpression.readReference file.prefixBytes (ScalarExpression.skip file.prefixBytes p)
      ScalarExpression.lookup file.prefixBytes names r.first r.after r.qualifierFirst r.qualifierAfter ≠ 0) :
    (Visibility.readHead file.text ctx catalog mask p).isSome = true ∧
      (primaries file ctx catalog mask (integerCallGuard file ctx catalog mask names) child .integer leaf).read p = leaf.read p := by
  refine ⟨(visible_iff bounded).mpr ⟨_, _, visible⟩, ?_⟩
  have unselected : integerCallGuard file ctx catalog mask names p = false := by
    apply Bool.eq_false_iff.mpr
    intro selected
    unfold integerCallGuard at selected
    exact bound (of_decide_eq_true selected).2.2.2.2.1
  simp only [primaries, unselected, Bool.false_eq_true, ↓reduceIte]

def InputsOriginal (file : OriginalFile) (caller : Caller) (g : InputGrammar file.prefixBytes ReadExpression) : Prop :=
  ∀ {formal p v}, file.first ≤ p → p ≤ file.prefixBytes.length + 1 → g.At formal p v → PayloadFacts file caller p v

theorem primaries_original {file : OriginalFile} {caller ctx catalog mask selectCall child kind leaf} (valid : file.Valid)
    (ordinary : leaf.Original caller (embedScalar kind)) (args : InputsOriginal file caller child) :
    (primaries file ctx catalog mask selectCall child kind leaf).Original caller (embedScalar kind) := by
  intro p v started bounded source
  cases source with
  | leaf _ original => exact ordinary started bounded original
  | call _ original =>
    change PayloadFacts file caller p ((callResult file p kind _).input _)
    rw [callResult_input]
    exact original.materialize_in_unit started bounded valid
      (fun _ _ _ later limit arg => args (Nat.le_trans started (Nat.le_of_lt later)) limit arg)

def scalarAtom (v : ScalarExpression.Parsed) : Parsed IntegerOperand := ⟨v.after, ⟨.existing v.expression, []⟩⟩

def shapeAtom (q : ScalarExpression.ArrayAttributes.ParsedQuery) : Parsed IntegerOperand :=
  ⟨q.after, ⟨.existing (.literal (q.query.bounds q.shape).lower), []⟩⟩

inductive ObjectAt (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask : NameSpan) (p : Nat) : Parsed IntegerOperand → Prop
  | ordinary {v} : ScalarExpression.AtomAt text names mask.first mask.after false p v → ObjectAt text names arrays mask p (scalarAtom v)
  | shape {q} : (¬ ∃ v, ScalarExpression.AtomAt text names mask.first mask.after false p v) →
      ScalarExpression.ArrayAttributes.At text names arrays p mask.first mask.after false q →
      ObjectAt text names arrays mask p (shapeAtom q)

/-- The scalar and array-attribute terminals are the same source productions
used by the existing table reader. Component selection uses a separate subscript. -/
def objects (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask : NameSpan) : Grammar text IntegerOperand where
  read := fun p =>
    match ScalarExpression.atom text p names mask.first mask.after false with
    | some v => some (scalarAtom v)
    | none => (ScalarExpression.ArrayAttributes.parse text p names arrays mask.first mask.after).map shapeAtom
  At := ObjectAt text names arrays mask
  recognizes := by
    intro p r bounded
    constructor
    · intro parsed
      split at parsed
      · cases parsed
        exact .ordinary (ScalarExpression.atom_sound bounded (by assumption))
      · rename_i absent
        obtain ⟨q, read, rfl⟩ := Option.map_eq_some_iff.mp parsed
        refine .shape ?_ (ScalarExpression.ArrayAttributes.at_iff.mpr read)
        rintro ⟨v, source⟩
        rw [ScalarExpression.atom_complete bounded source] at absent
        contradiction
    · intro source
      cases source with
      | ordinary original => simp only [ScalarExpression.atom_complete bounded original]
      | shape noObject original =>
        split
        · rename_i v found
          exact False.elim (noObject ⟨v, ScalarExpression.atom_sound bounded found⟩)
        · simp only [ScalarExpression.ArrayAttributes.at_iff.mp original, Option.map_some]
  bounds := by
    intro p r bounded source
    cases source with
    | ordinary original => exact ScalarExpression.atom_bounds bounded (ScalarExpression.atom_complete bounded original)
    | shape _ original => exact ScalarExpression.ArrayAttributes.parse_bounds bounded (ScalarExpression.ArrayAttributes.at_iff.mp original)

/-- Raw lookup tables may expose both meanings of the same qualified spelling.
For P.F the callable resolver succeeds, while the integer production reads
the existing scalar at row one. -/
private theorem qualified_scalar_overlap :
    let file : OriginalFile := .single [80, 46, 70]
    let row : ScalarExpression.Binding :=
      { first := 3, after := 4, qualifierFirst := 1, qualifierAfter := 2, bounds := .full, isStatic := false }
    let ctx : Predicate.ParseContext := { names := [], hasArguments := false, scalarNames := [row] }
    let lib : PackageBindings.Metadata :=
      { nameFirst := 1
        nameAfter := 2
        completed := 1
        routines := [{ kind := .function, specName := ⟨3, 4⟩ }] }
    let catalog : Visibility.Catalog := ⟨.main, {}, lib, {}, [], true⟩
    let leaf := objects file.prefixBytes ctx.scalarNames ctx.arrayTable {}
    let selected := integerCallGuard file ctx catalog {} ctx.scalarNames
    Visibility.readHead file.text ctx catalog {} 1 = some (.packageFunction 1, 4) ∧ selected 1 = false ∧
      ((primaries file ctx catalog {} selected (noInputs file.prefixBytes) .integer leaf).read 1).bind
        (fun result => result.value.term.callFree) = some (.name 1) := by
  decide +kernel

theorem objects_original {file : OriginalFile} {caller names arrays mask} :
    (objects file.prefixBytes names arrays mask).Original caller ExpressionActual.integer := by
  intro p r _ _ source
  cases source <;> exact PayloadFacts.atom rfl trivial

end Silver.ScalarFunctions.Occurrence.Mixed
