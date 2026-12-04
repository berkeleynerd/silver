module

public import Silver.ScalarOutputNativeReading
public import Silver.ScalarInitializerStringLengths

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence Occurrence.Mixed OutputStatement NativeText Compose Integer

/-- The length interval of every accepted source operand is ordered. This
also covers an unexecuted Image with an empty Integer domain. -/
theorem ordered {names caller checker flow} (term : TextTerm) {s : LengthSummary}
    (found : term.inferLength names caller checker flow = some s) : s.minimumLength ≤ s.staticLength := by
  induction term generalizing s with
  | literal bytes =>
    simp only [TextTerm.inferLength, TextTerm.check] at found
    split at found
    · cases found; exact Nat.le_refl _
    · contradiction
  | reference slot =>
    simp only [TextTerm.inferLength, TextTerm.check, Option.map_eq_some_iff] at found
    obtain ⟨_, ⟨cell, _, rfl⟩, rfl⟩ := found
    cases cell.domain <;> exact Nat.le_refl _
  | argument =>
    simp only [TextTerm.inferLength, TextTerm.check] at found
    split at found
    · cases found; exact Nat.le_refl _
    · contradiction
  | image term =>
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp found
    cases empty : b.isEmpty with
    | true => simp [LengthSummary.ofImage, empty]
    | false =>
      have range : b.Contains b.lower := ⟨Int.le_refl _, by simpa [Interval.isEmpty] using empty⟩
      obtain ⟨lo, hi⟩ := Image.length_interval b b.lower range
      simpa [LengthSummary.ofImage, empty] using Nat.le_trans lo hi
  | slice i a b =>
    obtain ⟨_, checked, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨base, _, next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨x, _, next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨y, _, next⟩ := Option.bind_eq_some_iff.mp next
    split at next
    · rename_i ok
      cases next
      obtain ⟨left, right, _⟩ := of_decide_eq_true ok
      change StringIndexing.sliceMinimum x y ≤ StringIndexing.sliceMaximum x y
      simp only [StringIndexing.sliceMinimum, StringIndexing.sliceMaximum, StringIndexing.sliceLength]
      omega
    · contradiction
  | characterAt i index =>
    obtain ⟨_, checked, rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp next
    split at next
    · cases next; exact Nat.le_refl _
    · contradiction
  | concatenate left right il ir =>
    obtain ⟨a, l, tail⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨b, r, finish⟩ := Option.bind_eq_some_iff.mp tail
    cases finish
    exact Nat.add_le_add (il l) (ir r)

theorem parts_ordered {text : Source} {ctx : Predicate.ParseContext} {g : Grammar text IntegerOperand}
    {origin checker flow kind p v pieces} (parts : Parts ctx g origin checker flow kind p v pieces) :
    ∀ x ∈ pieces, x.value.minimumLength ≤ x.value.staticLength := by
  induction parts with
  | atom piece _ _ _ _ ready =>
    intro x hit
    cases List.mem_singleton.mp hit
    exact ordered _ ready.1
  | group _ _ _ ih => exact ih
  | first _ ih => exact ih
  | append _ _ _ il ir =>
    intro x member
    exact (List.mem_append.mp member).elim (il x) (ir x)

end Silver.ScalarFunctions.Initializers.StringReader
