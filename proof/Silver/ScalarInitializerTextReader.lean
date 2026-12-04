module

public import Silver.ScalarInitializerTextSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence
open ScalarExpression (SymbolAt symbol symbolAt_iff)

/-- Decode the bytes between the original quote delimiters. A doubled quote
contributes a single byte. Acceptance still uses the native Literal_End rules. -/
def quotedBytes (text : Source) (p : Nat) : Source :=
  if p > text.length then []
  else if Cursor.byteAt text p = 34 then
    if p < text.length ∧ Cursor.byteAt text (p + 1) = 34 then 34 :: quotedBytes text (p + 2) else []
  else Cursor.byteAt text p :: quotedBytes text (p + 1)
termination_by text.length + 1 - p
decreasing_by all_goals omega

theorem quotedBytes_exact {text bytes p after} (original : Output.LiteralAt text p bytes after) :
    quotedBytes text p = bytes := by
  induction original with
  | close bound quote stop => rw [quotedBytes]; simp [Nat.not_lt.mpr bound, quote, stop]
  | quote bound quote next _ ih => rw [quotedBytes]; simp [Nat.not_lt.mpr (Nat.le_of_lt bound), quote, bound, next, ih]
  | character bound different _ _ _ ih => rw [quotedBytes]; simp [Nat.not_lt.mpr bound, different, ih]

structure ResolvedTextName (text : Source) (ctx : Predicate.ParseContext) (p : Nat) where
  after : Nat
  target : Nat
  info : Bindings.BindingInfo
  source : TextNameAt text ctx p after target info

def resolveTextName (text : Source) (ctx : Predicate.ParseContext) (p : Nat) : Option (ResolvedTextName text ctx p) :=
  let first := Compose.skipAt text p
  let after := Compose.nameAfter text first
  let target := Compose.lookupName text ctx.names first after
  if ok : target ≠ 0 ∧ ScalarExpression.lookup text ctx.scalarNames first after = 0 then
    match found : ctx.names.get target with
    | none => none
    | some info => some ⟨after, target, info, ⟨by
        have span := Compose.lookupName_found ok.1
        have present : after ≠ 0 := by omega
        have ends : Compose.nameAfter text first = Named.identifierEnd text first := by simp [Compose.nameAfter, span.1]
        simpa only [after, ends] using Named.identifierEnd_sound text first (ends ▸ present),
        rfl, ok.1, found, ok.2⟩⟩
  else none

/-- Selection of a typed leaf uses the original bytes and the reached binding
metadata before consulting the Integer grammar at any embedded operand. -/
inductive TextHead (text : Source) (ctx : Predicate.ParseContext) (p : Nat) : TextKind → Type
  | ready {kind} (after : Nat) (reading : TextReading)
      (source : ∀ g, TextSyntax text ctx g kind p after reading) : TextHead text ctx p kind
  | image (start : Nat) (head : ImagePrefixAt text ctx p start) : TextHead text ctx p .string
  | element (name : ResolvedTextName text ctx p) (start : Nat) (string : name.info.isCharacter = false)
      (fixed : name.info.dynamic = false) (opened : SymbolAt text name.after 40 start)
      (marked : Mixed.GroupScan.contains text start .indexRange = false) : TextHead text ctx p .character
  | slice (name : ResolvedTextName text ctx p) (start : Nat) (string : name.info.isCharacter = false)
      (fixed : name.info.dynamic = false) (opened : SymbolAt text name.after 40 start)
      (marked : Mixed.GroupScan.contains text start .indexRange = true) : TextHead text ctx p .string

def readImageHead (text : Source) (ctx : Predicate.ParseContext) (p : Nat) : Option (TextHead text ctx p .string) :=
  let first := Compose.skipAt text p
  let after := Compose.fixedAfter text first "integer" true
  let attr := Compose.skipAt text (Compose.fixedAfter text after "'" false)
  let stop := Compose.nameAfter text attr
  let start := Compose.fixedAfter text stop "(" false
  if ok : ctx.integerHidden text = false ∧ after ≠ 0 ∧ Compose.lookupName text ctx.names first after = 0 ∧
      ScalarExpression.lookup text ctx.scalarNames first after = 0 ∧ ArrayBindings.lookup text ctx.arrayNames first after = 0 ∧
      ArrayBindings.lookupType text ctx.arrayTypes first after = 0 ∧ attr ≠ 0 ∧ attr < stop ∧
      Named.nameIs text attr stop ("image".toList.map Char.toNat) = true ∧ p < start then
    some (.image start (by
      rcases ok with ⟨visible, typed, strings, scalars, arrays, types, present, ordered, named, advanced⟩
      exact ⟨visible, ⟨typed, strings, scalars, arrays, types⟩, ⟨present, ordered, named, rfl⟩, advanced⟩))
  else none

def stringHead (text : Source) (ctx : Predicate.ParseContext) (p : Nat) : Option (TextHead text ctx p .string) :=
  let first := Compose.skipAt text p
  let after := Output.literalEnd text (first + 1)
  if literal : first ≠ 0 ∧ first ≤ text.length ∧ Cursor.byteAt text first = 34 ∧ after ≠ 0 then
    some (.ready after (.literal (quotedBytes text (first + 1))) (fun _ => by
      obtain ⟨bytes, source⟩ := Output.literalAt_sound text (first + 1) literal.2.2.2
      exact .stringLiteral literal.1 literal.2.2.1 ((quotedBytes_exact source).symm ▸ source)))
  else match resolveTextName text ctx p with
  | none => readImageHead text ctx p
  | some name =>
    if isString : name.info.isCharacter = false then
      if plain : Compose.fixedAfter text name.after "(" false = 0 then
        some (.ready name.after (.reference name.target) (fun _ => .stringName name.source isString plain))
      else
        let start := symbol text name.after 40
        if valid : name.info.dynamic = false ∧ start ≠ 0 ∧ Mixed.GroupScan.contains text start .indexRange = true then
          some (.slice name start isString valid.1 (symbolAt_iff.mpr ⟨rfl, valid.2.1⟩) valid.2.2)
        else none
    else readImageHead text ctx p

def characterHead (text : Source) (ctx : Predicate.ParseContext) (p : Nat) : Option (TextHead text ctx p .character) :=
  let first := Compose.skipAt text p
  let after := Compose.characterLiteralAfter text first
  if literal : after ≠ 0 then
    some (.ready after (.literal [Cursor.byteAt text (first + 1)]) (fun _ => .characterLiteral (Compose.characterLiteral_sound literal)))
  else do
    let name ← resolveTextName text ctx p
    if typed : name.info.isCharacter = true then
      some (.ready name.after (.reference name.target) (fun _ => .characterName name.source typed))
    else
      let start := symbol text name.after 40
      if valid : name.info.dynamic = false ∧ start ≠ 0 ∧ Mixed.GroupScan.contains text start .indexRange = false then
        some (.element name start (Bool.eq_false_iff.mpr typed) valid.1 (symbolAt_iff.mpr ⟨rfl, valid.2.1⟩) valid.2.2)
      else none

def textHead (text : Source) (ctx : Predicate.ParseContext) (p : Nat) : (kind : TextKind) → Option (TextHead text ctx p kind)
  | .string => stringHead text ctx p
  | .character => characterHead text ctx p

def TextReading.parsed (r : TextReading) (after : Nat) : Mixed.Parsed TextReading :=
  ⟨after, ⟨r, componentEntries r.components⟩⟩

def closeAfter (text : Source) (p : Nat) : Option Nat :=
  let closed := symbol text p 41
  if closed = 0 then none else some closed

theorem closeAfter_iff {text p after} : closeAfter text p = some after ↔ SymbolAt text p 41 after := by
  rw [symbolAt_iff]
  simp only [closeAfter]
  split <;> simp_all <;> omega

def rangeAfter (text : Source) (p : Nat) : Option Nat :=
  let after := Compose.fixedAfter text p ".." false
  if after = 0 then none else some after

theorem rangeAfter_iff {text p after} : rangeAfter text p = some after ↔ PunctuationAt text p ".." after := by
  rw [punctuation_iff (by decide)]
  simp only [rangeAfter]
  split <;> simp_all <;> omega

/-- After a typed prefix, only calls on strictly later Integer cursors and
actual delimiter reads can contribute operands and occurrences. -/
def TextHead.read (g : Mixed.Grammar text IntegerOperand) : TextHead text ctx p k → Option (Mixed.Parsed TextReading)
  | .ready after reading _ => some (reading.parsed after)
  | .image start _ => do
    let value ← g.read start
    let after ← closeAfter text value.after
    some ((TextReading.image ⟨start, value⟩).parsed after)
  | .element name start .. => do
    let value ← g.read start
    let after ← closeAfter text value.after
    some ((TextReading.element name.target ⟨start, value⟩).parsed after)
  | .slice name start .. => do
    let low ← g.read start
    let separator ← rangeAfter text low.after
    let high ← g.read separator
    let after ← closeAfter text high.after
    if sliceEndpointsAllowed text ctx p low.value.term high.value.term then
      some ((TextReading.slice name.target ⟨start, low⟩ ⟨separator, high⟩).parsed after)
    else none

structure ParsedTextAt {text : Source} (ctx : Predicate.ParseContext) (g : Mixed.Grammar text IntegerOperand)
    (k : TextKind) (p : Nat) (r : Mixed.Parsed TextReading) : Prop where
  source : TextSyntax text ctx g k p r.after r.value.term
  entries : r.value.entries = componentEntries r.value.term.components

theorem TextHead.read_original {text ctx p k g r} (head : TextHead text ctx p k) (bound : p ≤ text.length + 1)
    (found : head.read g = some r) : ParsedTextAt ctx g k p r := by
  cases head with
  | ready after reading source => cases found; exact ⟨source _, rfl⟩
  | image start head =>
    obtain ⟨v, parsed, next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨after, closed, done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    exact ⟨.image head ((g.recognizes head.bounded).mp parsed) (closeAfter_iff.mp closed), rfl⟩
  | element name start str fixed openAt marked =>
    have bounded := (Mixed.symbol_extent (name.source.extent bound).2 openAt).2
    obtain ⟨v, parsed, next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨after, closed, done⟩ := Option.bind_eq_some_iff.mp next
    cases done
    exact ⟨.element name.source str fixed openAt marked ((g.recognizes bounded).mp parsed) (closeAfter_iff.mp closed), rfl⟩
  | slice name start str fixed openAt marked =>
    have bounded := (Mixed.symbol_extent (name.source.extent bound).2 openAt).2
    obtain ⟨lo, low, next⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨sep, mid, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨hi, high, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨after, closed, done⟩ := Option.bind_eq_some_iff.mp next
    split at done
    · rename_i allowed
      cases done
      have lower := (g.recognizes bounded).mp low
      have sepBound : sep ≤ text.length + 1 := by
        rw [← ((punctuation_iff (by decide)).mp (rangeAfter_iff.mp mid)).1]
        exact Compose.fixedAfter_result_bound _ _ _ _ (by decide)
      exact ⟨.slice name.source str fixed openAt marked lower (rangeAfter_iff.mp mid) ((g.recognizes sepBound).mp high)
        (closeAfter_iff.mp closed) allowed, rfl⟩
    · contradiction

end Silver.ScalarFunctions.Initializers
