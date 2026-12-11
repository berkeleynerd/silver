module

public import Silver.ScalarInitializerOriginalComponents
public import Silver.ScalarCallMixedGroupMarks
public import Silver.ScalarCallReadCounts
public import Silver.ComposeCharacterReading

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence
open ScalarExpression (SymbolAt)

inductive TextKind | string | character
  deriving DecidableEq

def TextReading.literal (bytes : Source) : TextReading := ⟨.literal bytes, [], rfl⟩
def TextReading.reference (target : Nat) : TextReading := ⟨.reference target, [], rfl⟩
def TextReading.image (value : Component IntegerOperand) : TextReading := ⟨.image value.term, [value], rfl⟩
def TextReading.element (target : Nat) (value : Component IntegerOperand) : TextReading :=
  ⟨.characterAt target value.term, [value], rfl⟩
def TextReading.slice (target : Nat) (lo hi : Component IntegerOperand) : TextReading :=
  ⟨.slice target lo.term hi.term, [lo, hi], rfl⟩
def TextReading.concatenate (left right : TextReading) : TextReading :=
  ⟨.concatenate left.term right.term, left.components ++ right.components,
    by simp only [List.map_append, left.integers, right.integers, TextTerm.integerOperands]⟩

/-- The name before a reference or fixed subscript is resolved in the source
String/Character table, with the scalar hiding check from the typed readers. -/
structure TextNameAt (text : Source) (ctx : Predicate.ParseContext) (p after target : Nat)
    (info : Bindings.BindingInfo) : Prop where
  spelling : ∃ bytes, Named.IdentifierAt text (Compose.skipAt text p) bytes after
  selected : Compose.lookupName text ctx.names (Compose.skipAt text p) after = target
  positive : target ≠ 0
  typed : ctx.names.get target = some info
  unmasked : ScalarExpression.lookup text ctx.scalarNames (Compose.skipAt text p) after = 0

/-- The prefix computations of Image_At precede any call to its Integer
reader. The signed operand returned by that reader keeps its own source span. -/
structure ImagePrefixAt (text : Source) (ctx : Predicate.ParseContext) (p start : Nat) : Prop where
  visible : ctx.integerHidden text = false
  typed : let first := Compose.skipAt text p
    let after := Compose.fixedAfter text first "integer" true
    after ≠ 0 ∧ Compose.lookupName text ctx.names first after = 0 ∧
      ScalarExpression.lookup text ctx.scalarNames first after = 0 ∧
      ArrayBindings.lookup text ctx.arrayNames first after = 0 ∧
      ArrayBindings.lookupType text ctx.arrayTypes first after = 0
  attributeName : let after := Compose.fixedAfter text (Compose.skipAt text p) "integer" true
    let first := Compose.skipAt text (Compose.fixedAfter text after "'" false)
    let stop := Compose.nameAfter text first
    first ≠ 0 ∧ first < stop ∧ Named.nameIs text first stop ("image".toList.map Char.toNat) = true ∧
      Compose.fixedAfter text stop "(" false = start
  advance : p < start

theorem ImagePrefixAt.bounded {text ctx p start} (head : ImagePrefixAt text ctx p start) :
    start ≤ text.length + 1 := by
  rw [← head.attributeName.2.2.2]
  exact Compose.fixedAfter_result_bound _ _ _ _ (by decide)

/-- Indexed_At permits nonstatic endpoints only outside the guarded region
of this particular slice. A call stays nonstatic even with literal actuals. -/
def sliceEndpointsAllowed (text : Source) (ctx : Predicate.ParseContext) (p : Nat) (low high : IntegerOperand) : Bool :=
  !((!low.sourceStatic ctx.scalarNames || !high.sourceStatic ctx.scalarNames) &&
    Compose.guardedAt text ctx.contextFirst p 0 false false)

/-- The typed source tree records each slice's conditional-position check
and the extents of its operands. Parentheses and concatenations retain
their grouping for the subsequent range and work checks. -/
inductive TextSyntax (text : Source) (ctx : Predicate.ParseContext) (integers : Mixed.Grammar text IntegerOperand) :
    TextKind → Nat → Nat → TextReading → Prop
  | stringLiteral {p after bytes} : Compose.skipAt text p ≠ 0 → Cursor.byteAt text (Compose.skipAt text p) = 34 →
    Output.LiteralAt text (Compose.skipAt text p + 1) bytes after →
    TextSyntax text ctx integers .string p after (.literal bytes)
  | characterLiteral {p byte after} : Compose.CharacterLiteralAt text (Compose.skipAt text p) byte after →
    TextSyntax text ctx integers .character p after (.literal [byte])
  | stringName {p after target info} : TextNameAt text ctx p after target info → info.isCharacter = false →
    Compose.fixedAfter text after "(" false = 0 → TextSyntax text ctx integers .string p after (.reference target)
  | characterName {p after target info} : TextNameAt text ctx p after target info → info.isCharacter = true →
    TextSyntax text ctx integers .character p after (.reference target)
  | image {p start after value} : ImagePrefixAt text ctx p start → integers.At start value →
    SymbolAt text value.after 41 after → TextSyntax text ctx integers .string p after (.image ⟨start, value⟩)
  | element {p nameAfter start after target info value} : TextNameAt text ctx p nameAfter target info →
    info.isCharacter = false → info.dynamic = false → SymbolAt text nameAfter 40 start →
    Mixed.GroupScan.contains text start .indexRange = false → integers.At start value →
    SymbolAt text value.after 41 after → TextSyntax text ctx integers .character p after (.element target ⟨start, value⟩)
  | slice {p nameAfter start separator after target info low high} : TextNameAt text ctx p nameAfter target info →
    info.isCharacter = false → info.dynamic = false → SymbolAt text nameAfter 40 start →
    Mixed.GroupScan.contains text start .indexRange = true → integers.At start low →
    PunctuationAt text low.after ".." separator → integers.At separator high → SymbolAt text high.after 41 after →
    sliceEndpointsAllowed text ctx p low.value.term high.value.term = true →
    TextSyntax text ctx integers .string p after (.slice target ⟨start, low⟩ ⟨separator, high⟩)
  | grouped {kind p opened innerAfter after reading} : SymbolAt text p 40 opened →
    TextSyntax text ctx integers kind opened innerAfter reading → SymbolAt text innerAfter 41 after →
    TextSyntax text ctx integers kind p after reading
  | concatenate {p next leftAfter after left right} : TextSyntax text ctx integers .string p leftAfter left →
    SymbolAt text leftAfter 38 next → TextSyntax text ctx integers .string next after right →
    TextSyntax text ctx integers .string p after (.concatenate left right)

theorem TextNameAt.extent {text ctx p after target info} (name : TextNameAt text ctx p after target info)
    (bound : p ≤ text.length + 1) : p < after ∧ after ≤ text.length + 1 := by
  obtain ⟨bytes, original⟩ := name.spelling
  have span := Named.identifier_bounds original
  have skip := ScalarExpression.skip_bounds text p bound
  exact ⟨Nat.lt_of_le_of_lt skip.1 span.2.2.1, span.2.2.2⟩

private theorem range_extent {text : Source} {p after : Nat} (token : PunctuationAt text p ".." after)
    (bounded : p ≤ text.length + 1) : p < after ∧ after ≤ text.length + 1 := by
  obtain ⟨same, nz⟩ := (punctuation_iff (by decide : 0 < "..".toList.length)).mp token
  exact same ▸ And.intro (Compose.Expressions.model_fixed_advances _ _ _ _ bounded (by decide) (same ▸ nz))
    (Compose.Expressions.model_fixed_valid _ _ _ _ bounded)

structure TextParts (integers : Mixed.Grammar text IntegerOperand) (p after : Nat) (reading : TextReading) : Prop where
  extent : p < after ∧ after ≤ text.length + 1
  source : ∀ c ∈ reading.components, p ≤ c.start ∧ c.start < c.parsed.after ∧
    c.parsed.after ≤ after ∧ integers.At c.start c.parsed
  ordered : reading.components.Pairwise (fun a b => a.parsed.after ≤ b.start)
  noArgument : reading.term.usesArgument = false

private theorem onePart {text : Source} {integers : Mixed.Grammar text IntegerOperand}
    {p start after : Nat} {value : Mixed.Parsed IntegerOperand} (reading : TextReading)
    (one : reading.components = [⟨start, value⟩]) (ordinary : reading.term.usesArgument = false)
    (first : p < start) (bound : start ≤ text.length + 1) (operand : integers.At start value)
    (close : SymbolAt text value.after 41 after) : TextParts integers p after reading := by
  have child := integers.bounds bound operand
  have last := Mixed.symbol_extent child.2 close
  refine ⟨⟨by omega, last.2⟩, ?_, by simp [one], ordinary⟩
  intro c member
  rw [one, List.mem_singleton] at member
  cases member
  exact ⟨Nat.le_of_lt first, child.1, Nat.le_of_lt last.1, operand⟩

theorem TextSyntax.parts {text ctx integers kind p after reading}
    (source : TextSyntax text ctx integers kind p after reading) (bounded : p ≤ text.length + 1) :
    TextParts integers p after reading := by
  induction source with
  | stringLiteral _ _ original =>
    have span := Output.literalAt_bounds original
    have skip : _ ≤ Compose.skipAt text _ := (ScalarExpression.skip_bounds text _ bounded).1
    exact ⟨⟨by omega, span.2.1⟩, (fun _ h => by cases h), .nil, rfl⟩
  | characterLiteral original =>
    have skip : _ ≤ Compose.skipAt text _ := (ScalarExpression.skip_bounds text _ bounded).1
    have endAt := original.following
    have limit := original.bounded
    exact ⟨⟨by omega, by omega⟩, (fun _ h => by cases h), .nil, rfl⟩
  | stringName name _ _ | characterName name _ =>
    exact ⟨name.extent bounded, (fun _ h => by cases h), .nil, rfl⟩
  | image head operand close =>
    exact onePart _ rfl rfl head.advance head.bounded operand close
  | element name _ _ openAt _ operand close =>
    have object := name.extent bounded
    have start := Mixed.symbol_extent object.2 openAt
    exact onePart _ rfl rfl (Nat.lt_trans object.1 start.1) start.2 operand close
  | slice name _ _ openAt _ low separator high close =>
    have object := name.extent bounded
    have start := Mixed.symbol_extent object.2 openAt
    have lo := integers.bounds start.2 low
    have mid := range_extent separator lo.2
    have hi := integers.bounds mid.2 high
    have last := Mixed.symbol_extent hi.2 close
    refine ⟨⟨by omega, last.2⟩, ?_, ?_, rfl⟩
    · intro c member
      rcases List.mem_cons.mp member with rfl | tail
      · exact ⟨by dsimp only; omega, lo.1, by dsimp only; omega, low⟩
      · cases List.mem_singleton.mp tail
        exact ⟨by dsimp only; omega, hi.1, Nat.le_of_lt last.1, high⟩
    · exact .cons (fun _ h => (List.mem_singleton.mp h) ▸ Nat.le_of_lt mid.1) (List.pairwise_singleton ..)
  | grouped openAt _ close ih =>
    have start := Mixed.symbol_extent bounded openAt
    have inner := ih start.2
    have last := Mixed.symbol_extent inner.extent.2 close
    refine ⟨⟨by have := inner.extent.1; omega, last.2⟩, ?_, inner.ordered, inner.noArgument⟩
    intro c member
    obtain ⟨first, progress, finish, parsed⟩ := inner.source c member
    exact ⟨Nat.le_trans (Nat.le_of_lt start.1) first, progress, Nat.le_trans finish (Nat.le_of_lt last.1), parsed⟩
  | concatenate _ amp _ il ir =>
    have left := il bounded
    have start := Mixed.symbol_extent left.extent.2 amp
    have right := ir start.2
    refine ⟨⟨by have := left.extent.1; have := right.extent.1; omega, right.extent.2⟩, ?_,
      List.pairwise_append.mpr ⟨left.ordered, right.ordered, ?_⟩, ?_⟩
    · intro c member
      rcases List.mem_append.mp member with a | b
      · obtain ⟨first, progress, last, parsed⟩ := left.source c a
        exact ⟨first, progress, by have := right.extent.1; omega, parsed⟩
      · obtain ⟨first, progress, last, parsed⟩ := right.source c b
        exact ⟨by have := left.extent.1; omega, progress, last, parsed⟩
    · intro a l b r
      have before := (left.source a l).2.2.1
      have later := (right.source b r).1
      omega
    · simp only [TextReading.concatenate, TextTerm.usesArgument, left.noArgument, right.noArgument, Bool.or_self]

/-- A typed Character comparison reads exactly one byte, including a fixed
String element selected by a reached, possibly call-bearing Integer operand. -/
theorem TextSyntax.character_summary {text ctx g kind p after reading}
    (source : TextSyntax text ctx g kind p after reading) (character : kind = .character)
    (metadata : Compose.NamesBoundsValid ctx.names) (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    {summary : Compose.LengthSummary}
    (checked : reading.term.inferLength (TextNames.ofBindings ctx.names) caller checker flow = some summary) :
    summary = ⟨1, 1, 0, false⟩ := by
  induction source with
  | stringLiteral | stringName | image | slice | concatenate => contradiction
  | characterLiteral literal =>
    have printable := literal.printable
    simpa [TextReading.literal, TextTerm.inferLength, TextTerm.check, printable, maxSourceLength,
      TextEstimate.fixed, StringObjectBounds.Bounds.canonical, StringObjectBounds.Bounds.length,
      Bindings.Bound.summary, Compose.LengthSummary.ofExact, eq_comm] using checked
  | @characterName _ _ target info name typed =>
    have valid := (metadata _ _ name.typed).2.2
    rw [typed] at valid
    obtain ⟨fixed, _, first, last⟩ := Compose.fixedBoundsValid_character valid
    have cell : TextNames.ofBindings ctx.names target = some ⟨.fixed ⟨1, 1⟩, info.mutable⟩ := by
      simp only [TextNames.ofBindings, name.typed, Option.map_some, fixed, Bool.false_eq_true,
        ↓reduceIte, Compose.BindingInfo.objectBounds, first, last]
    change ((TextNames.ofBindings ctx.names target).map (fun c => c.domain.estimate)).map TextEstimate.length =
      some summary at checked
    rw [cell] at checked
    exact (Option.some.inj checked).symm
  | element =>
    obtain ⟨est, found, rfl⟩ := Option.map_eq_some_iff.mp checked
    obtain ⟨base, _, next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨indices, _, finished⟩ := Option.bind_eq_some_iff.mp next
    split at finished
    · cases finished; rfl
    · contradiction
  | grouped _ _ _ ih => exact ih character checked

theorem TextSyntax.original_form {file : OriginalFile} {ctx : Predicate.ParseContext} {g kind p after reading}
    {span : ApplicationUnits.Span} (source : TextSyntax file.prefixBytes ctx g kind p after reading)
    (within : file.Contains span) (starts : span.first < p) (bounded : p ≤ file.prefixBytes.length + 1)
    (ends : after ≤ span.after) (s : Scope) {entry : EntryContext} {before : Facts}
    (original : g.Original (s.caller entry before) ExpressionActual.integer)
    (earlier : EarlierBodiesReady entry.schema s.earlier) (index : Nat) (cell : TextCell)
    (fresh : before.texts index = none) : (originalText file span s index cell reading).Form entry before := by
  have parts := source.parts bounded
  have components : ComponentsAt span g reading.components := by
    refine ⟨?_, parts.ordered⟩
    intro c member
    obtain ⟨lo, progress, last, parsed⟩ := parts.source c member
    exact ⟨⟨by omega, by omega, by omega⟩, parsed⟩
  exact original_text_form s cell (components.tables within original) earlier fresh

end Silver.ScalarFunctions.Initializers

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
open Initializers ScalarReadEffects

/-- Read effects of the written text term and each nested call's original actuals. -/
def textReads (origin : ReadEffects.Context) (v : Parsed TextReading) : ReadEffect :=
  unionReads (ReadEffects.text origin v.value.term.term)
    (ReadEffects.collect (v.value.entries.map (ReadEffects.arguments origin)))

end Silver.ScalarFunctions.Occurrence.Mixed.OutputStatement
