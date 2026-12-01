module

public import Silver.ScalarInitializerText

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Compose Integer

/-- A String that passes the declaration's exact-length test has either no
bytes, a positive fixed length, or one input-length contribution. A null
slice can have an interval for either endpoint, even if both lengths are zero. -/
inductive Geometry
  | null (first last : Interval)
  | fixed (first : Int) (additional : Nat)
  | argument

def Geometry.estimate : Geometry → TextEstimate
  | .null first last => ⟨{}, first, last⟩
  | .fixed first n => ⟨⟨n + 1, n + 1, 0, false⟩, .singleton first, .singleton (first + n)⟩
  | .argument => .dynamic

def Geometry.capacity : Geometry → Nat
  | .null .. => 0
  | .fixed _ n => n + 1
  | .argument => maxSourceLength

def Geometry.Valid : Geometry → Prop
  | .null first last => first.Bounded ∧ last.Bounded
  | .fixed first _ => 1 ≤ first ∧ first ≤ (maxBindings : Int) * maxSourceLength
  | .argument => True

/-- On two null values the right value supplies both endpoints. On a
nonempty fixed left it supplies its length. The declaration's capacity test
allows an input-length contribution only alongside null fixed values. -/
def Geometry.combine : Geometry → Geometry → Geometry
  | .null .., right => right
  | .fixed first n, .null .. => .fixed first n
  | .fixed first n, .fixed _ m => .fixed first (n + (m + 1))
  | .fixed .., .argument | .argument, _ => .argument

theorem Geometry.combine_assoc (a b c : Geometry) : (a.combine b).combine c = a.combine (b.combine c) := by
  cases a <;> cases b <;> cases c <;> simp [combine, Nat.add_comm, Nat.add_left_comm]

theorem Geometry.valid_combine {a b : Geometry} (va : a.Valid) (vb : b.Valid) : (a.combine b).Valid := by
  cases a <;> cases b <;> first | exact va | exact vb | trivial

theorem Geometry.capacity_combine {a b : Geometry} (fit : a.capacity + b.capacity ≤ maxSourceLength) :
    (a.combine b).capacity = a.capacity + b.capacity := by
  cases a <;> cases b <;> simp only [capacity, combine, Nat.zero_add, Nat.add_zero, maxSourceLength] at * <;> omega

private theorem full_join (b : Interval) (valid : b.Bounded) : Interval.full.join b = .full := by
  have inhabited : Interval.full.isEmpty = false := by decide
  have lo := valid.1.1
  have hi := valid.2.2
  simp only [Interval.join, inhabited, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · simp only [Interval.full, Int.min_eq_left lo, Int.max_eq_left hi]

theorem Geometry.estimate_capacity (a : Geometry) : a.estimate.length.upper.length maxSourceLength = a.capacity := by
  cases a <;> simp [estimate, capacity, TextEstimate.dynamic, LengthSummary.ofExact, Bindings.Bound.summary,
    LengthSummary.upper, Bindings.Summary.length]

/-- For an accepted group, the typed concatenation test gives exactly the
endpoints of its flat list. The slot bound keeps each grouped intermediate
nonnull upper endpoint in the native Integer range. -/
theorem Geometry.concatenate {a b : Geometry} (va : a.Valid) (vb : b.Valid)
    (fit : a.capacity + b.capacity ≤ maxSourceLength) :
    a.estimate.concatenate b.estimate = some (a.combine b).estimate := by
  have total : (a.estimate.length.add b.estimate.length).upper.length maxSourceLength = a.capacity + b.capacity := by
    rw [← a.estimate_capacity, ← b.estimate_capacity]
    simp [LengthSummary.add, LengthSummary.upper, Bindings.Summary.length, Nat.add_mul, Nat.add_assoc,
      Nat.add_left_comm]
  simp only [TextEstimate.concatenate, total, Nat.not_lt.mpr fit, ↓reduceIte, estimate_capacity]
  cases a with
  | null low high =>
    change some ⟨({} : LengthSummary).add b.estimate.length, b.estimate.first, b.estimate.last⟩ = some b.estimate
    rw [LengthSummary.zero_add]
  | fixed first n =>
    have bound := va.2
    have limit : (maxBindings : Int) * maxSourceLength + maxSourceLength ≤ maxValue := by decide
    cases b with
    | null low high =>
      have safe : first + (n : Int) ≤ maxValue := by
        simp only [capacity] at fit
        omega
      simp [capacity, estimate, combine, Interval.singleton, LengthSummary.add, safe]
    | fixed next m =>
      have safe : first + ((n : Int) + ((m : Int) + 1)) ≤ maxValue := by
        simp only [capacity] at fit
        omega
      simp [capacity, estimate, combine, Interval.singleton, LengthSummary.add, safe, Int.add_assoc,
        Nat.add_comm, Nat.add_left_comm]
    | argument =>
      simp only [capacity] at fit
      omega
  | argument =>
    cases b with
    | null low high =>
      have zero : ¬ maxSourceLength = 0 := by decide
      change Interval.Bounded low ∧ Interval.Bounded high at vb
      simp [capacity, estimate, combine, TextEstimate.dynamic, LengthSummary.ofExact, Bindings.Bound.summary,
        LengthSummary.add, zero, Interval.full]
      exact ⟨full_join low vb.1, full_join high vb.2⟩
    | fixed next m =>
      simp only [capacity] at fit
      omega
    | argument =>
      simp only [capacity, maxSourceLength] at fit
      omega

end Silver.ScalarFunctions.Initializers.StringReader
