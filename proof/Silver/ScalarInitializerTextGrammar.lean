module

public import Silver.ScalarInitializerTextReader

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence
open ScalarExpression (SymbolAt symbol symbolAt_iff)

/-- Independent leaf productions after prefix classification. The exact
integer grammar is used at the written Image operand or subscript bounds. -/
def TextHead.At (g : Mixed.Grammar text IntegerOperand) : TextHead text ctx p k → Mixed.Parsed TextReading → Prop
  | .ready after reading _, r => reading.parsed after = r
  | .image start _, r => ∃ v, g.At start v ∧ ∃ after, SymbolAt text v.after 41 after ∧
      (TextReading.image ⟨start, v⟩).parsed after = r
  | .element name start .., r => ∃ v, g.At start v ∧ ∃ after, SymbolAt text v.after 41 after ∧
      (TextReading.element name.target ⟨start, v⟩).parsed after = r
  | .slice name start .., r => ∃ lo, g.At start lo ∧ ∃ mid, PunctuationAt text lo.after ".." mid ∧
      ∃ hi, g.At mid hi ∧ ∃ after, SymbolAt text hi.after 41 after ∧
      sliceEndpointsAllowed text ctx p lo.value.term hi.value.term = true ∧
      (TextReading.slice name.target ⟨start, lo⟩ ⟨mid, hi⟩).parsed after = r

theorem rangeAfter_extent {text p after} (bound : p ≤ List.length text + 1) (token : PunctuationAt text p ".." after) :
    p < after ∧ after ≤ text.length + 1 := by
  obtain ⟨eq, nz⟩ := (punctuation_iff (by decide)).mp token
  exact eq ▸ And.intro (Compose.Expressions.model_fixed_advances _ _ _ _ bound (by decide) (eq ▸ nz))
    (Compose.fixedAfter_result_bound _ _ _ _ (by decide))

private theorem readOne_iff {text : Source} (g : Mixed.Grammar text IntegerOperand) (start : Nat)
    (bound : start ≤ text.length + 1) (make : Mixed.Parsed IntegerOperand → TextReading) (r : Mixed.Parsed TextReading) :
    (g.read start).bind (fun v => (closeAfter text v.after).bind (fun a => some ((make v).parsed a))) = some r ↔
    ∃ v, g.At start v ∧ ∃ after, SymbolAt text v.after 41 after ∧ (make v).parsed after = r := by
  simp only [Option.bind_eq_some_iff, g.recognizes bound, closeAfter_iff, Option.some.injEq]

theorem TextHead.read_iff {text ctx p k g r} (head : TextHead text ctx p k) (bound : p ≤ text.length + 1) :
    head.read g = some r ↔ head.At g r := by
  cases head with
  | ready => simp [read, At]
  | image start imageHead => exact readOne_iff g start imageHead.bounded _ r
  | element name start _ _ opened _ => exact readOne_iff g start (Mixed.symbol_extent (name.source.extent bound).2 opened).2 _ r
  | slice name start str fixed opened marks =>
    have bounded := (Mixed.symbol_extent (name.source.extent bound).2 opened).2
    constructor
    · intro found
      obtain ⟨lo, low, next⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨mid, separator, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨hi, high, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨after, last, result⟩ := Option.bind_eq_some_iff.mp next
      have source := (g.recognizes bounded).mp low
      have token := rangeAfter_iff.mp separator
      have later := (rangeAfter_extent (g.bounds bounded source).2 token).2
      split at result
      · exact ⟨lo, source, mid, token, hi, (g.recognizes later).mp high, after, closeAfter_iff.mp last,
          by assumption, Option.some.inj result⟩
      · contradiction
    · rintro ⟨lo, low, mid, token, hi, high, after, last, allowed, rfl⟩
      have later := (rangeAfter_extent (g.bounds bounded low).2 token).2
      exact Option.bind_eq_some_iff.mpr ⟨lo, (g.recognizes bounded).mpr low, Option.bind_eq_some_iff.mpr
        ⟨mid, rangeAfter_iff.mpr token, Option.bind_eq_some_iff.mpr ⟨hi, (g.recognizes later).mpr high,
          Option.bind_eq_some_iff.mpr ⟨after, closeAfter_iff.mpr last, ite_eq_left allowed⟩⟩⟩⟩

theorem TextHead.replace {text ctx p k r} {g h : Mixed.Grammar text IntegerOperand} {lower : Nat}
    (head : TextHead text ctx p k) (start : lower ≤ p) (bound : p ≤ text.length + 1)
    (includes : g.IncludesFrom h (lower + 1)) (source : head.At g r) : head.At h r := by
  cases head with
  | ready => exact source
  | image _ head =>
    obtain ⟨v, child, rest⟩ := source
    exact ⟨v, includes (by have := head.advance; omega) head.bounded child, rest⟩
  | element name _ _ _ opened _ =>
    have nameSpan := name.source.extent bound
    have openSpan := Mixed.symbol_extent nameSpan.2 opened
    obtain ⟨v, child, rest⟩ := source
    exact ⟨v, includes (by omega) openSpan.2 child, rest⟩
  | slice name _ _ _ opened _ =>
    have nameSpan := name.source.extent bound
    have openSpan := Mixed.symbol_extent nameSpan.2 opened
    obtain ⟨lo, low, mid, token, hi, high, rest⟩ := source
    have lowSpan := g.bounds openSpan.2 low
    have separator := rangeAfter_extent lowSpan.2 token
    exact ⟨lo, includes (by omega) openSpan.2 low, mid, token, hi, includes (by omega) separator.2 high, rest⟩

def textAtoms (text : Source) (ctx : Predicate.ParseContext) (g : Mixed.Grammar text IntegerOperand) (k : TextKind) :
    Mixed.Grammar text TextReading where
  read := fun p => (textHead text ctx p k).bind (TextHead.read g)
  At := fun p r => ∃ head, textHead text ctx p k = some head ∧ head.At g r
  recognizes := by
    intro p r bounded
    simp only [Option.bind_eq_some_iff]
    exact exists_congr (fun head => and_congr_right (fun _ => head.read_iff bounded))
  bounds := by
    rintro p r bounded ⟨head, _, parsed⟩
    exact ((head.read_original bounded ((head.read_iff bounded).mpr parsed)).source.parts bounded).extent

def OriginalTextGrammar {text : Source} (ctx : Predicate.ParseContext) (g : Mixed.Grammar text IntegerOperand)
    (k : TextKind) (reader : Mixed.Grammar text TextReading) : Prop :=
  ∀ {p r}, p ≤ text.length + 1 → reader.At p r → ParsedTextAt ctx g k p r

theorem textAtoms_original {text ctx g k} : OriginalTextGrammar ctx g k (textAtoms text ctx g k) := by
  rintro p r bounded ⟨head, _, parsed⟩
  exact head.read_original bounded ((head.read_iff bounded).mpr parsed)

def ampersands (text : Source) : Mixed.OperatorGrammar text Unit where
  read := fun p => let after := symbol text p 38; if after = 0 then none else some (after, ())
  At := fun p after _ => SymbolAt text p 38 after
  recognizes := by
    rintro p after ⟨⟩ _
    rw [symbolAt_iff]
    dsimp only
    split <;> simp_all <;> omega
  bounds := fun b t => Mixed.symbol_extent b t

def textLevel (ctx : Predicate.ParseContext) (g : Mixed.Grammar text IntegerOperand) (k : TextKind)
    (inner : Mixed.Grammar text TextReading) : Mixed.Grammar text TextReading :=
  let primary := Mixed.groups (textAtoms text ctx g k) inner id
  match k with
  | .string => Mixed.chain (ampersands text) primary primary (fun _ => TextReading.concatenate)
  | .character => primary

private theorem concat_original {text ctx g p} {operand : Mixed.Grammar text TextReading}
    (original : OriginalTextGrammar ctx g .string operand) (bound : p ≤ text.length + 1) {left result : Mixed.Parsed TextReading}
    (head : ParsedTextAt ctx g .string p left)
    (tail : Mixed.TailAt (ampersands text) operand (fun _ => TextReading.concatenate) left result) :
    ParsedTextAt ctx g .string p result := by
  induction tail with
  | stop => exact head
  | next token child _ ih =>
    have gap := Mixed.symbol_extent (head.source.parts bound).extent.2 token
    have rhs := original gap.2 child
    apply ih
    exact ⟨.concatenate head.source token rhs.source, by
      simp only [Mixed.Parsed.binary, TextReading.concatenate, componentEntries, List.flatMap_append, head.entries, rhs.entries]⟩

theorem textLevel_original {text ctx g k inner} (children : OriginalTextGrammar ctx g k inner) :
    OriginalTextGrammar ctx g k (textLevel (text := text) ctx g k inner) := by
  have groups : OriginalTextGrammar ctx g k (Mixed.groups (textAtoms text ctx g k) inner id) := by
    intro p r bounded source
    cases source with
    | atom _ leaf => exact textAtoms_original bounded leaf
    | grouped opened parsed closed =>
      have inside := children (Mixed.symbol_extent bounded opened).2 parsed
      exact ⟨.grouped opened inside.source closed, inside.entries⟩
  cases k with
  | character => intro p r bound source; exact groups bound source
  | string =>
    rintro p r bound ⟨h, first, tail⟩
    exact concat_original groups bound (groups bound first) tail

def textDepth (ctx : Predicate.ParseContext) (g : Mixed.Grammar text IntegerOperand) (k : TextKind) : Nat → Mixed.Grammar text TextReading
  | 0 => Mixed.emptyGrammar text
  | n + 1 => textLevel ctx g k (textDepth ctx g k n)

theorem textDepth_original (ctx : Predicate.ParseContext) (g : Mixed.Grammar text IntegerOperand) (k : TextKind) (depth : Nat) :
    OriginalTextGrammar ctx g k (textDepth ctx g k depth) := by
  induction depth with
  | zero => rintro _ _ _ h; contradiction
  | succ n ih => exact textLevel_original ih

theorem textLevel_include {text ctx k} {a b : Mixed.Grammar text IntegerOperand} {x y : Mixed.Grammar text TextReading} {lower}
    (ints : a.IncludesFrom b (lower + 1)) (inner : x.IncludesFrom y (lower + 1)) :
    (textLevel ctx a k x).IncludesFrom (textLevel ctx b k y) lower := by
  have leaves : (textAtoms text ctx a k).IncludesFrom (textAtoms text ctx b k) lower := by
    rintro p r first bound ⟨h, head, original⟩
    exact ⟨h, head, h.replace first bound ints original⟩
  have groups : (Mixed.groups (textAtoms text ctx a k) x id).IncludesFrom
      (Mixed.groups (textAtoms text ctx b k) y id) lower := Mixed.groups_include leaves inner
  cases k with
  | character => intro p r start bound source; exact groups start bound source
  | string =>
    intro p r start bound source
    exact Mixed.chain_includes (tokens := ampersands text) (applyOp := fun _ => TextReading.concatenate)
      groups groups start bound source

theorem textDepth_complete {text ctx k} (g : Mixed.Grammar text IntegerOperand) (fuel n lower : Nat)
    (enough : text.length + 1 - lower < fuel) :
    (textDepth ctx g k n).IncludesFrom (textDepth ctx g k fuel) lower := by
  induction fuel generalizing n lower with
  | zero => omega
  | succ fuel ih =>
    by_cases last : text.length + 1 ≤ lower
    · intro start bound source
      have extent := (textDepth ctx g k n).bounds bound source
      omega
    · cases n with
      | zero => intro start bound source; contradiction
      | succ n => exact textLevel_include (fun _ _ original => original) (ih n (lower + 1) (by omega))

/-- No externally chosen parenthesis-depth limit is needed. Every recursive
String or Character group advances at least one byte in the original unit. -/
def textGrammar (ctx : Predicate.ParseContext) (g : Mixed.Grammar text IntegerOperand) (k : TextKind) : Mixed.Grammar text TextReading :=
  textDepth ctx g k (text.length + 2)

theorem textGrammar_iff {text : Source} {g : Mixed.Grammar text IntegerOperand} {ctx k p r}
    (bound : p ≤ text.length + 1) :
    (textGrammar ctx g k).read p = some r ↔ ∃ n, (textDepth ctx g k n).At p r := by
  rw [(textGrammar ctx g k).recognizes bound]
  exact ⟨fun source => ⟨_, source⟩, fun ⟨n, source⟩ =>
    textDepth_complete g (text.length + 2) n p (by omega) (Nat.le_refl _) bound source⟩

theorem textGrammar_original {text : Source} {g : Mixed.Grammar text IntegerOperand} {ctx k p r}
    (bound : p ≤ text.length + 1)
    (found : (textGrammar ctx g k).read p = some r) : ParsedTextAt ctx g k p r := by
  obtain ⟨n, source⟩ := (textGrammar_iff bound).mp found
  exact textDepth_original ctx g k n bound source

theorem textGrammar_include {text ctx k lower} {a b : Mixed.Grammar text IntegerOperand}
    (ints : a.IncludesFrom b (lower + 1)) : (textGrammar ctx a k).IncludesFrom (textGrammar ctx b k) lower := by
  have levels (n : Nat) : (textDepth ctx a k n).IncludesFrom (textDepth ctx b k n) lower := by
    induction n generalizing lower with
    | zero => intro p r start bound source; contradiction
    | succ n ih =>
      exact textLevel_include ints (ih (fun start bound source => ints (Nat.le_trans (Nat.le_succ _) start) bound source))
  intro p r start bound source
  exact levels (text.length + 2) start bound source

end Silver.ScalarFunctions.Initializers
