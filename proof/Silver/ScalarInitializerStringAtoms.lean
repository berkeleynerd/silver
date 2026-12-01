module

public import Silver.ScalarInitializerStringFields
public import Silver.ScalarOutputIndexedText

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence Occurrence.Mixed NativeText Compose Integer StringObjectBounds

/-- Geometry supplied by one particular source atom, with every field that
the elaborating scanner uses, and its independent typed term check. -/
structure Leaf (names : Bindings.BindingEnvironment) (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    (term : TextTerm) (v : ValueResult) (g : Geometry) : Prop where
  valid : g.Valid
  checked : term.check (TextNames.ofBindings names) caller checker flow = some g.estimate
  native : g.atom v = v
  operands : v.operands ≠ 0
  named : v.nonliteralSeen = term.nonliteral

/-- A bound supplied by a valid declared nonnull predecessor is far enough
from Integer'Last to accommodate a whole admitted concatenation. -/
theorem binding_range {names : Bindings.BindingEnvironment} {slot info}
    (metadata : NamesBoundsValid names) (count : names.length ≤ maxBindings) (selected : names.get slot = some info)
    (fixed : info.dynamic = false) (string : info.isCharacter = false) (nonnull : info.staticLength ≠ 0) :
    1 ≤ info.firstIndex ∧ info.firstIndex ≤ info.lastIndex ∧ info.lastIndex ≤ (maxBindings : Int) * maxSourceLength := by
  have valid := fixedBoundsValid_nonempty (by simpa [fixed, string] using (metadata _ _ selected).2.2) nonnull
  have slotBound : slot ≤ maxBindings := Nat.le_trans (selected_binding_bounds selected).2 count
  exact ⟨valid.1, valid.2.1, Int.le_trans valid.2.2 (by
    simp only [maxSourceLength]
    omega)⟩

theorem fixed_geometry (b : Bounds) (valid : b.Valid) (limit : b.isNull = false → b.first ≤ (maxBindings : Int) * maxSourceLength) :
    ∃ g : Geometry, g.Valid ∧ g.isArgument = false ∧ g.estimate = .fixed b := by
  cases size : b.length with
  | zero =>
    exact ⟨.null (.singleton b.first) (.singleton b.last), ⟨⟨valid.1,valid.1⟩,⟨valid.2.1,valid.2.1⟩⟩,
      rfl, by simp [Geometry.estimate, TextEstimate.fixed, LengthSummary.ofExact, Bindings.Bound.summary, size]⟩
  | succ n =>
    have nonnull : b.isNull = false := Bool.eq_false_iff.mpr (fun empty => by
      have := (Bounds.null_iff_length_zero b).mp empty
      omega)
    have last := Bounds.nonnull_length b nonnull
    have first : 1 ≤ b.first := valid.2.2.resolve_left (fun h => by simp [Bounds.isNull, h] at nonnull)
    refine ⟨.fixed b.first n, ⟨first, limit nonnull⟩, rfl, ?_⟩
    have equal : b.first + (n : Int) = b.last := by omega
    simp [Geometry.estimate, TextEstimate.fixed, LengthSummary.ofExact, Bindings.Bound.summary, size, equal]

theorem literal_leaf (names : Bindings.BindingEnvironment) (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    (bytes : Source) (after first : Nat) (printable : bytes.all Output.printable = true)
    (size : bytes.length ≤ maxSourceLength) :
    let value : ValueResult := ⟨after, first, bytes.length, bytes.length, false, false, false, 0, 1, .singleton 1, .singleton bytes.length⟩
    ∃ g, Leaf names caller checker flow (.literal bytes) value g := by
  let bounds := Bounds.canonical bytes.length
  have valid : bounds.Valid := by
    simp only [bounds, Bounds.Valid, Bounds.canonical, InRange, minValue, maxValue, maxSourceLength] at *
    omega
  obtain ⟨g, good, fixed, estimate⟩ := fixed_geometry bounds valid (fun _ => (by decide : (1 : Int) ≤ (maxBindings : Int) * maxSourceLength))
  refine ⟨g, good, ?_, ?_, Nat.one_ne_zero, rfl⟩
  · simp [TextTerm.check, printable, size, estimate, bounds]
  · simp [Geometry.atom, estimate, fixed, TextEstimate.fixed, bounds,
      LengthSummary.ofExact, Bindings.Bound.summary, Bounds.canonical, Bounds.length]

theorem reference_leaf {names : Bindings.BindingEnvironment} (caller : Caller) (checker : Checker) (flow : Predicate.Flow)
    (h : IndexedAtom.Head) (metadata : NamesBoundsValid names) (count : names.length ≤ maxBindings)
    (selected : names.get h.target = some h.info) (string : h.info.isCharacter = false) :
    ∃ g, Leaf names caller checker flow (.reference h.target) (ValueAtom.reference h).toValueResult g := by
  have bounded := metadata _ _ selected
  cases dynamic : h.info.dynamic with
  | true =>
    have zero := BindingInfo.dynamicLength_of_fixedBounds bounded.2.2 dynamic
    refine ⟨.argument, trivial, ?_, ?_, Nat.one_ne_zero, rfl⟩
    · simp [TextTerm.check, TextNames.ofBindings, selected, dynamic, TextDomain.estimate, Geometry.estimate]
    · simp [Geometry.atom, Geometry.estimate, Geometry.isArgument, ValueAtom.reference, dynamic, zero,
        TextEstimate.dynamic, LengthSummary.ofExact, Bindings.Bound.summary]
  | false =>
    have size := BindingInfo.boundsValid_length bounded dynamic
    have upper (notNull : h.info.objectBounds.isNull = false) :
        h.info.objectBounds.first ≤ (maxBindings : Int) * maxSourceLength := by
      have nonempty : h.info.staticLength ≠ 0 := fun zero =>
        (Bool.eq_false_iff.mp notNull) ((Bounds.null_iff_length_zero _).mpr (size.trans zero))
      have range := binding_range metadata count selected dynamic string nonempty
      exact Int.le_trans range.2.1 range.2.2
    obtain ⟨g, good, fixed, estimate⟩ := fixed_geometry h.info.objectBounds (BindingInfo.boundsValid_valid bounded dynamic) upper
    refine ⟨g, good, ?_, ?_, Nat.one_ne_zero, rfl⟩
    · simp [TextTerm.check, TextNames.ofBindings, selected, dynamic, TextDomain.estimate, estimate]
    · simp [Geometry.atom, estimate, fixed, TextEstimate.fixed, ValueAtom.reference, dynamic,
        LengthSummary.ofExact, Bindings.Bound.summary, BindingInfo.objectBounds]
      exact size

end Silver.ScalarFunctions.Initializers.StringReader
