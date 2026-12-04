module

public import Silver.ScalarInitializerStringScan

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence.Mixed NativeText Compose

def lengths : List Piece → LengthSummary
  | [] => {}
  | piece :: rest => piece.value.toValueResult.lengthSummary.add (lengths rest)

theorem lengths_append (a b : List Piece) : lengths (a ++ b) = (lengths a).add (lengths b) := by
  induction a with
  | nil => simp [lengths]
  | cons piece rest ih => simp only [List.cons_append, lengths, ih, LengthSummary.add_assoc]

theorem Steps.lengths {e s xs z} (walk : Steps e s xs z) : z.length = s.length.add (StringReader.lengths xs) := by
  induction walk with
  | nil => exact (LengthSummary.add_zero _).symm
  | @cons before piece pieces _ _ _ ih =>
    rw [ih]
    exact LengthSummary.add_assoc before.length piece.value.toValueResult.lengthSummary (StringReader.lengths pieces)

theorem Steps.split {e s xs ys z} (walk : Steps e s (xs ++ ys) z) :
    ∃ middle, Steps e s xs middle ∧ Steps e middle ys z := by
  induction xs generalizing s with
  | nil => exact ⟨s, .nil, walk⟩
  | cons piece xs ih =>
    cases walk with
    | cons accept rest =>
      obtain ⟨middle, left, right⟩ := ih rest
      exact ⟨middle, .cons accept left, right⟩

def capacity (s : LengthSummary) : Nat := s.upper.length maxSourceLength

theorem capacity_add (a b : LengthSummary) : capacity (a.add b) = capacity a + capacity b := by
  simp [capacity, LengthSummary.add, LengthSummary.upper, Bindings.Summary.length, Nat.add_mul, Nat.add_assoc,
    Nat.add_left_comm]

def Exact (s : LengthSummary) : Prop := s.minimumLength = s.staticLength ∧ s.empty = false

theorem lengths_ordered {pieces : List Piece} (leaves : ∀ x ∈ pieces, x.value.minimumLength ≤ x.value.staticLength) :
    (lengths pieces).minimumLength ≤ (lengths pieces).staticLength := by
  induction pieces with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    exact Nat.add_le_add (leaves x List.mem_cons_self) (ih (fun p h => leaves p (List.mem_cons_of_mem x h)))

/-- Exact total length and the false empty-domain bit imply both facts at
every actual leaf. This implication uses the native lower/upper length order. -/
theorem exact_leaves {pieces : List Piece} (complete : Exact (lengths pieces))
    (ordered : ∀ x ∈ pieces, x.value.minimumLength ≤ x.value.staticLength) :
    ∀ x ∈ pieces, Exact x.value.toValueResult.lengthSummary := by
  induction pieces with
  | nil => simp
  | cons piece xs ih =>
    have each (x : Piece) (h : x ∈ xs) := ordered x (List.mem_cons_of_mem piece h)
    have whole := lengths_ordered each
    have first := ordered piece List.mem_cons_self
    obtain ⟨sum, clear⟩ := complete
    change piece.value.minimumLength + (lengths xs).minimumLength =
      piece.value.staticLength + (lengths xs).staticLength at sum
    change (piece.value.emptyValue || (lengths xs).empty) = false at clear
    have bits := Bool.or_eq_false_iff.mp clear
    intro x present
    rcases List.mem_cons.mp present with rfl | tail
    · exact ⟨show x.value.minimumLength = x.value.staticLength by omega, bits.1⟩
    · exact ih ⟨by omega, bits.2⟩ each x tail

end Silver.ScalarFunctions.Initializers.StringReader
