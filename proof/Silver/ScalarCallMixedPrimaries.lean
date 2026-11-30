module

public import Silver.ScalarCallMixedSigned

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

inductive PrimaryAt (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (child : InputGrammar file.prefixBytes ReadExpression) (kind : FunctionBindings.ScalarKind)
    (leaf : Grammar file.prefixBytes (ScalarTerm kind)) (p : Nat) : Parsed (ScalarTerm kind) → Prop
  | leaf {input} : (¬ ∃ callee after, Visibility.HeadAt file.text ctx catalog mask p callee after) → leaf.At p input →
      PrimaryAt file ctx catalog mask child kind leaf p input
  | call {original} : WrittenCallAt file.text ctx catalog mask child p kind original →
      PrimaryAt file ctx catalog mask child kind leaf p (callResult file p kind original)

def primaries (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (child : InputGrammar file.prefixBytes ReadExpression) (kind : FunctionBindings.ScalarKind)
    (leaf : Grammar file.prefixBytes (ScalarTerm kind)) : Grammar file.prefixBytes (ScalarTerm kind) where
  read := fun p =>
    if (Visibility.readHead file.text ctx catalog mask p).isSome then
      (readWrittenCall file.text ctx catalog mask child.read p kind).map (callResult file p kind)
    else leaf.read p
  At := PrimaryAt file ctx catalog mask child kind leaf
  recognizes := by
    intro p value bounded
    constructor
    · intro parsed
      split at parsed
      · obtain ⟨original, source, rfl⟩ := Option.map_eq_some_iff.mp parsed
        exact .call ((readWrittenCall_iff bounded).mp source)
      · rename_i hidden
        exact .leaf (fun found => hidden ((visible_iff bounded).mpr found)) ((leaf.recognizes bounded).mp parsed)
    · intro source
      cases source with
      | leaf hidden original =>
        exact (ite_eq_right (fun found => hidden ((visible_iff bounded).mp found))).trans ((leaf.recognizes bounded).mpr original)
      | call original =>
        have visible := (visible_iff bounded).mpr ⟨_, _, original.header.head⟩
        simp only [visible, ↓reduceIte, (readWrittenCall_iff bounded).mpr original, Option.map_some]
  bounds := by
    intro p input bounded source
    cases source with
    | leaf _ original => exact leaf.bounds bounded original
    | call original => exact original.bounds bounded

def InputsOriginal (file : OriginalFile) (caller : Caller) (g : InputGrammar file.prefixBytes ReadExpression) : Prop :=
  ∀ {formal p v}, file.first ≤ p → p ≤ file.prefixBytes.length + 1 → g.At formal p v → PayloadFacts file caller p v

theorem primaries_original {file : OriginalFile} {caller ctx catalog mask child kind leaf} (valid : file.Valid)
    (ordinary : leaf.Original caller (embedScalar kind)) (args : InputsOriginal file caller child) :
    (primaries file ctx catalog mask child kind leaf).Original caller (embedScalar kind) := by
  intro p v started bounded source
  cases source with
  | leaf _ original => exact ordinary started bounded original
  | call original =>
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

theorem objects_original {file : OriginalFile} {caller names arrays mask} :
    (objects file.prefixBytes names arrays mask).Original caller ExpressionActual.integer := by
  intro p r _ _ source
  cases source <;> exact PayloadFacts.atom rfl trivial

end Silver.ScalarFunctions.Occurrence.Mixed
