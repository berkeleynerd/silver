module

public import Silver.ScalarExpressionFunctionPackageShape
public import Silver.ScalarCallReachedDepth
public import Silver.ScalarInitializerLengthRelations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageReaderShapes
open Occurrence Occurrence.Mixed Occurrence.ReadEffects.Locality Predicate
open ExpressionFunctions.PackageShape

/-- Scalar-only package frames give each original nested argument a scalar
footprint, including arguments reached through a Boolean chain. -/
def ConditionShape (g : ConditionGrammar text) : Prop :=
  ∀ {facts p r}, g.At facts p r → ParsedShape booleanScalar r.original

structure ReadersShape {text : Source} (r : ReachedReaders text) : Prop where
  integer : ∀ mode facts, GrammarShape (r.integer mode facts) integerScalar
  condition : ∀ mode, ConditionShape (r.condition mode)

theorem text_syntax {text ctx g kind p after reading}
    (integers : GrammarShape g integerScalar)
    (source : TextSyntax text ctx g kind p after reading) :
    textScalar reading.term ∧ Entries (componentEntries reading.components) := by
  induction source with
  | stringLiteral | characterLiteral | stringName | characterName => exact ⟨trivial, entries_nil⟩
  | image _ source _ | element _ _ _ _ _ source _ =>
    simpa only [TextReading.image, TextReading.element, componentEntries, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, Component.term, ParsedShape, textScalar] using integers source
  | slice _ _ _ _ _ low _ high _ =>
    exact ⟨⟨(integers low).1, (integers high).1⟩, by
      simpa only [TextReading.slice, componentEntries, List.flatMap_cons, List.flatMap_nil,
        List.append_nil] using entries_append (integers low).2 (integers high).2⟩
  | grouped _ _ _ ih => exact ih
  | concatenate _ _ _ left right =>
    exact ⟨⟨left.1, right.1⟩, by
      simpa only [TextReading.concatenate, componentEntries, List.flatMap_append] using entries_append left.2 right.2⟩

theorem text_atoms {text ctx g kind} (integers : GrammarShape g integerScalar) :
    GrammarShape (textAtoms text ctx g kind) (fun t => textScalar t.term) := by
  rintro p r ⟨head, _, source⟩
  cases head with
  | ready after reading original =>
    cases source
    exact text_syntax integers (original g)
  | image start _ | element name start _ _ _ _ =>
    obtain ⟨v, parsed, after, _, rfl⟩ := source
    simpa only [TextReading.parsed, TextReading.image, TextReading.element, componentEntries,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, Component.term, ParsedShape, textScalar] using integers parsed
  | slice name start _ _ _ _ =>
    obtain ⟨lo, low, mid, _, hi, high, after, _, _, rfl⟩ := source
    exact ⟨⟨(integers low).1, (integers high).1⟩, by
      simpa only [TextReading.parsed, TextReading.slice, componentEntries, List.flatMap_cons,
        List.flatMap_nil, List.append_nil] using entries_append (integers low).2 (integers high).2⟩

theorem text_grammar {text ctx g kind} (integers : GrammarShape g integerScalar) :
    GrammarShape (textGrammar (text := text) ctx g kind) (fun t => textScalar t.term) := by
  have depth (n : Nat) : GrammarShape (textDepth ctx g kind n) (fun t => textScalar t.term) := by
    induction n with
    | zero => intro p r source; contradiction
    | succ n ih =>
      have primary : GrammarShape (Mixed.groups (textAtoms text ctx g kind) (textDepth ctx g kind n) id) (fun t => textScalar t.term) :=
        group_shape (group := id) (text_atoms integers) ih (fun _ h => h)
      cases kind with
      | character => intro p v read; exact primary read
      | string =>
        intro p v read
        exact chain_shape (tokens := ampersands text) (op := fun _ => TextReading.concatenate)
          primary primary (fun _ _ _ a b => ⟨a, b⟩) read
  intro p v read
  exact depth (text.length + 2) read

theorem text_relations {text ctx g kind} (integers : GrammarShape g integerScalar) :
    GrammarShape (originalTextRelations (text := text) ctx g kind) booleanScalar := by
  intro p r source
  cases source with
  | compared left _ _ right _ =>
    exact ⟨⟨(text_grammar integers left).1, (text_grammar integers right).1⟩,
      entries_append (text_grammar integers left).2 (text_grammar integers right).2⟩

theorem integer_relations {text : Source} {g : Grammar text IntegerOperand}
    (integers : GrammarShape g integerScalar) : GrammarShape (relations g integerRelation) booleanScalar := by
  intro p r source
  cases source with
  | single _ _ impossible => contradiction
  | compared left _ selected right =>
    cases selected
    exact ⟨⟨(integers left).1, (integers right).1⟩, entries_append (integers left).2 (integers right).2⟩

theorem groups {text : Source} {leaf child : ConditionGrammar text}
    (first : ConditionShape leaf) (nested : ConditionShape child) : ConditionShape (conditionGroups leaf child) := by
  intro facts p r source
  cases source with
  | atom _ original => exact first original
  | group _ original _ => exact ⟨(nested original).1, (nested original).2⟩

theorem factors {text : Source} {g : ConditionGrammar text} (shape : ConditionShape g) : ConditionShape (conditionFactors g) := by
  intro facts p r source
  cases source with
  | primary _ original => exact shape original
  | negated _ original => exact ⟨(shape original).1, (shape original).2⟩

theorem comparisons {text : Source} {g : ConditionGrammar text} (shape : ConditionShape g) : ConditionShape (conditionComparisons g) := by
  intro facts p r source
  cases source with
  | single original _ => exact shape original
  | compared left _ _ right => exact ⟨⟨(shape left).1, (shape right).1⟩, entries_append (shape left).2 (shape right).2⟩

theorem tail_shape {text : Source} {g : ConditionGrammar text} (shape : ConditionShape g)
    {start facts previous left result} (tail : ReachedTailAt (text := text) g.At start facts previous left result)
    (first : ParsedShape booleanScalar left.original) : ParsedShape booleanScalar result.original := by
  induction tail with
  | stop => exact first
  | @next previous left next op right final token permitted child allowed tail ih =>
    have second := shape child
    apply ih
    constructor
    · cases op <;> exact ⟨first.1, second.1⟩
    · exact entries_append first.2 second.2

theorem chain {text : Source} {g : ConditionGrammar text} (shape : ConditionShape g) : ConditionShape (conditionChain g) := by
  rintro facts p r ⟨head, original, tail⟩
  exact tail_shape shape tail (shape original)

private theorem boolean_atom_shape {text ctx p c after} (source : BooleanAtomAt text ctx p c after) : conditionScalar c := by
  cases source <;> trivial

theorem flags {file : OriginalFile} {ctx catalog mask facts mode args indices}
    (empty : ctx.arrayNames = []) (inputs : InputShape args) :
    GrammarShape (flagLeaves file ctx catalog mask facts mode args indices) booleanScalar := by
  intro p r source
  change (flagGrammar _ _ _ _ _ _ _ _ (flagKind file ctx catalog mask p)).At _ _ at source
  cases choice : flagKind file ctx catalog mask p <;> rw [choice] at source
  · contradiction
  · obtain ⟨c, _, original, rfl⟩ := source
    have shape : conditionScalar c := boolean_atom_shape original
    exact ⟨shape, entries_nil⟩
  · exact elements_shape (component := booleanComponent) (tab := ctx.arrayTable) (base := emptyGrammar file.prefixBytes)
      empty (fun h => False.elim h) source
  · obtain ⟨call, original, rfl⟩ := source
    exact ⟨trivial, call_entries original inputs⟩

theorem inputs {file : OriginalFile} {ctx mask facts model bodies ints conds}
    (empty : ctx.arrayNames = []) (integer : GrammarShape ints integerScalar) (condition : ConditionShape conds) :
    InputShape (reachedInputs file ctx mask facts model bodies ints conds) := by
  intro formal p r source
  cases source with
  | array _ _ original =>
    have member := original.member
    rw [empty] at member
    contradiction
  | boolean _ _ _ original => exact condition original
  | integer _ _ _ original _ _ _ => exact integer original

theorem lengths (text : Source) (ctx : ParseContext) : ConditionShape (initializerLengths text ctx) := by
  rintro facts p r ⟨left, right, a, b, progress⟩
  exact ⟨trivial, entries_nil⟩

theorem level {file : OriginalFile} {ctx catalog mask model bodies lengths}
    {previous : ReachedReaders file.prefixBytes} (empty : ctx.arrayNames = [])
    (lengthShape : ConditionShape lengths) (prior : ReadersShape previous) :
    ReadersShape (reachedLevel file ctx catalog mask model bodies lengths previous) := by
  let args := fun facts => previous.atFlow ctx mask model bodies facts
  have argShape (facts mode) : InputShape ((args facts).input mode) :=
    inputs empty (prior.integer mode facts) (prior.condition mode)
  let ints := fun mode facts => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args facts) mode)
  have intShape (mode facts) : GrammarShape (ints mode facts) integerScalar :=
    fun source => integer_level empty (argShape facts) (fun mode => prior.integer mode facts) mode source.1
  refine ⟨intShape, ?_⟩
  intro mode
  apply chain
  intro facts p r source
  let leaves := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode) (previous.integer .noElements) model bodies
  have leafShape : ConditionShape leaves := fun read => flags empty (argShape _ mode) read.1
  have fallback : ConditionShape (leaves.fallback (validityPrimary file.prefixBytes ctx mask)) := by
    rintro facts p r (read | ⟨_, valid⟩)
    · exact leafShape read
    · obtain ⟨_, _, _, rfl⟩ := valid
      exact ⟨trivial, entries_nil⟩
  let primary := conditionGroups (leaves.fallback (validityPrimary file.prefixBytes ctx mask)) (previous.condition mode)
  have primaryShape : ConditionShape primary := groups fallback (prior.condition mode)
  cases choice : relationKind file ctx catalog mask p
  all_goals simp only [ConditionGrammar.selected, choice] at source
  · exact comparisons (factors primaryShape) source
  · exact integer_relations (intShape mode facts) source.1
  · exact text_relations (intShape mode facts) source.2.1
  · exact text_relations (intShape mode facts) source.2.1
  · exact lengthShape source

/-- The physical bounded reader obtains its scalar locality from the actual
empty array table. There is no caller-supplied whole-expression shape premise. -/
theorem source {file : OriginalFile} {ctx catalog mask model bodies lengths}
    (empty : ctx.arrayNames = []) (lengthShape : ConditionShape lengths) :
    ReadersShape (reachedSource file ctx catalog mask model bodies lengths) := by
  have depth (n : Nat) : ReadersShape (reachedDepth file ctx catalog mask model bodies lengths n) := by
    induction n with
    | zero =>
      exact ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩
    | succ n ih => exact level empty lengthShape ih
  exact depth _

end Silver.ScalarFunctions.Initializers.PackageReaderShapes
