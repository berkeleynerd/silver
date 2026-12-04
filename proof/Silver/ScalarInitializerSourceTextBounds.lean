module

public import Silver.ScalarInitializerSourceArrayPrefix
public import Silver.ScalarInitializerTextGrammar
public import Silver.ComposeDeclarationBounds

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Occurrence Packages Integer

/-- The native String result uses placeholder endpoints after an argument
occurrence. The executing value still carries its actual Ada bounds. -/
def TextEstimate.stringResult (e : TextEstimate) (after : Nat) (named : Bool) : Compose.ExpressionResult where
  after := after
  minimumLength := e.length.minimumLength
  staticLength := e.length.staticLength
  dynamicCount := e.length.dynamicCount
  namedSeen := named
  emptyValue := e.length.empty
  firstIndex := if e.length.dynamicCount = 0 then e.first else .singleton 1
  lastIndex := if e.length.dynamicCount = 0 then e.last else .singleton 0

def textBinding (first after : Nat) (mutable character : Bool) (value : Compose.ValueResult) : Bindings.BindingInfo :=
  ⟨first, after, value.valueFirst, value.staticLength, value.dynamicSeen, mutable, character, value.firstIndex.lower, value.lastIndex.lower⟩

theorem textBinding_append (state : Compose.ParserState) (first after : Nat) (v : Compose.BindingValue)
    (mutable : Bool) (following : Nat) (character : Bool) :
    (Compose.addBinding state first after v mutable following character).names =
      state.names ++ [textBinding first after mutable character v.toValueResult] := rfl

def TextEstimate.StringAccepted (e : TextEstimate) (after : Nat) (named : Bool) (slot : Nat) : Prop :=
  let result := e.stringResult after named
  Compose.fits result maxSourceLength = true ∧ result.emptyValue = false ∧
    result.minimumLength = result.staticLength ∧ Compose.fixedDeclarationBounds result slot = true

instance {e after named slot} : Decidable (TextEstimate.StringAccepted e after named slot) := by
  unfold TextEstimate.StringAccepted
  infer_instance

theorem TextEstimate.string_accepts {e : TextEstimate} {after named slot} (accepted : e.StringAccepted after named slot)
    (first nameAfter : Nat) (mutable : Bool) :
    let result := e.stringResult after named
    let info := textBinding first nameAfter mutable false result.value
    e.accepts (TextCell.ofBinding info).domain = true := by
  obtain ⟨bounded, nonempty, length, geometry⟩ := accepted
  have coefficients := Compose.expressionResult_coefficients bounded nonempty
  change e.length.dynamicCount ≤ 1 ∧ (e.length.dynamicCount = 1 → e.length.staticLength = 0) at coefficients
  change e.length.empty = false at nonempty
  change e.length.minimumLength = e.length.staticLength at length
  have exactLength : e.length.exact = some e.length.upper := by
    simp only [Compose.LengthSummary.exact, nonempty, Bool.not_false, length, decide_true, Bool.and_self, ↓reduceIte]
  by_cases dynamic : e.length.dynamicCount = 1
  · have fixedPart := coefficients.2 dynamic
    simp only [TextEstimate.accepts, TextCell.ofBinding, textBinding, Compose.ExpressionResult.value, stringResult,
      dynamic, decide_true, ↓reduceIte, exactLength, TextDomain.lengthBound, Bindings.Bound.summary,
      Compose.LengthSummary.upper, fixedPart, Bool.and_true, decide_true]
  · have zero : e.length.dynamicCount = 0 := by omega
    have ends := Compose.fixedDeclarationBounds_singletons geometry (show (e.stringResult after named).dynamicCount = 0 from zero)
    have fields := (Bool.and_eq_true_iff.mp geometry).2
    simp only [stringResult, zero, ↓reduceIte, Nat.zero_ne_one, decide_false] at ends fields
    have len := Compose.fixedBoundsValid_length fields
    have point (b : Interval) (same : b.lower = b.upper) : b = .singleton b.lower := by
      cases b with
      | mk lo hi => change lo = hi at same; subst hi; rfl
    simp only [TextEstimate.accepts, TextCell.ofBinding, textBinding, Compose.ExpressionResult.value, stringResult,
      zero, ↓reduceIte, Nat.zero_ne_one, decide_false, Bool.false_eq_true, exactLength, TextDomain.lengthBound,
      Bindings.Bound.summary, Compose.LengthSummary.upper, Compose.BindingInfo.objectBounds, len,
      decide_true, Bool.true_and, decide_eq_true_eq]
    exact ⟨point _ ends.1, point _ ends.2⟩

theorem TextSyntax.character_estimate {text ctx g kind p after reading}
    (source : TextSyntax text ctx g kind p after reading) (character : kind = .character)
    (metadata : Compose.NamesBoundsValid ctx.names) (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    {e : TextEstimate} (checked : reading.term.check (TextNames.ofBindings ctx.names) caller checker flow = some e) :
    e = .fixed (.canonical 1) := by
  induction source with
  | stringLiteral | stringName | image | slice | concatenate => contradiction
  | characterLiteral literal =>
    simpa [TextReading.literal, TextTerm.check, literal.printable, maxSourceLength, eq_comm] using checked
  | @characterName _ _ target info name typed =>
    have valid := (metadata _ _ name.typed).2.2
    rw [typed] at valid
    obtain ⟨fixed, _, first, last⟩ := Compose.fixedBoundsValid_character valid
    have cell : TextNames.ofBindings ctx.names target = some ⟨.fixed ⟨1, 1⟩, info.mutable⟩ := by
      simp only [TextNames.ofBindings, name.typed, Option.map_some, fixed, Bool.false_eq_true,
        ↓reduceIte, Compose.BindingInfo.objectBounds, first, last]
    change ((TextNames.ofBindings ctx.names target).map (fun c => c.domain.estimate)) = some e at checked
    rw [cell] at checked
    exact (Option.some.inj checked).symm
  | element =>
    obtain ⟨base, _, next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨indices, _, finished⟩ := Option.bind_eq_some_iff.mp next
    split at finished
    · cases finished; rfl
    · contradiction
  | grouped _ _ _ ih => exact ih character checked

end Silver.ScalarFunctions.Initializers
