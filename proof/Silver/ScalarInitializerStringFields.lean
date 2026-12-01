module

public import Silver.ScalarInitializerStringGeometry
public import Silver.ScalarInitializerStringScan

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.StringReader
open Occurrence.Mixed NativeText Compose Integer

def Geometry.isArgument : Geometry → Bool
  | .argument => true
  | _ => false

/-- At the scanner boundary the original dynamic endpoints become 1 and 0. -/
def Geometry.fields (g : Geometry) (operands : Nat) (named : Bool) : Fields :=
  ⟨g.estimate.length, operands, named, if g.isArgument then .singleton 1 else g.estimate.first,
    if g.isArgument then .singleton 0 else g.estimate.last⟩

/-- A dynamic reference carries its own native endpoints before the scan
updates them. The cursor, operand count and name flag belong to the source leaf. -/
def Geometry.atom (g : Geometry) (v : ValueResult) : ValueResult :=
  {v with
    minimumLength := g.estimate.length.minimumLength
    staticLength := g.estimate.length.staticLength
    dynamicSeen := g.isArgument
    emptyValue := false
    firstIndex := if g.isArgument then v.firstIndex else g.estimate.first
    lastIndex := if g.isArgument then v.lastIndex else g.estimate.last}

theorem Geometry.fields_length (g : Geometry) (n : Nat) (named : Bool) :
    (g.fields n named).length = g.estimate.length := rfl

theorem Geometry.atom_length (g : Geometry) (v : ValueResult) : (g.atom v).lengthSummary = g.estimate.length := by
  cases g <;> rfl

/-- Combining the exact atoms of an admitted declaration gives the same
endpoints in the physical scanner and the typed expression. The count still
charges every nested scalar operand in a slice. -/
theorem Geometry.append_fields {a b : Geometry} (count : Nat) (named : Bool) (v : ValueResult)
    (va : a.Valid) (charged : count = 0 → a.capacity = 0) (fit : a.capacity + b.capacity ≤ maxSourceLength) :
    (a.fields count named).append true (b.atom v) =
      (a.combine b).fields (count + v.operands) (named || v.nonliteralSeen) := by
  have room : (maxBindings : Int) * maxSourceLength + maxSourceLength ≤ maxValue := by decide
  have minNonpos : minValue ≤ 0 := by decide
  cases a with
  | null first last =>
    cases b <;> simp [Geometry.fields, Geometry.atom, Fields.append, StringReader.fields, Fields.state, Action.update,
      combine, estimate, isArgument, TextEstimate.dynamic, LengthSummary.ofExact, Bindings.Bound.summary, concatenatedFirst, concatenatedLast]
  | argument =>
    cases b with
    | null first last =>
      simp [Geometry.fields, Geometry.atom, Fields.append, StringReader.fields, Fields.state, Action.update,
        combine, estimate, isArgument, TextEstimate.dynamic, LengthSummary.ofExact, Bindings.Bound.summary]
    | fixed next m => simp only [capacity] at fit; omega
    | argument => simp only [capacity, maxSourceLength] at fit; omega
  | fixed first n =>
    have pos := va.1
    have bound := va.2
    have used : count ≠ 0 := by intro zero; have := charged zero; simp [capacity] at this
    cases b with
    | argument => simp only [capacity] at fit; omega
    | null low high =>
      simp only [capacity] at fit
      have lo : minValue ≤ first + (n : Int) := by omega
      have hi : first + (n : Int) ≤ maxValue := by omega
      simp [Geometry.fields, Geometry.atom, Fields.append, StringReader.fields, Fields.state, Action.update,
        combine, estimate, isArgument, concatenatedFirst, concatenatedLast, Interval.isEmpty, Interval.singleton, used]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1 <;> omega
    | fixed next m =>
      simp only [capacity] at fit
      have lo : minValue ≤ first + (n : Int) + (m + 1 : Nat) := by omega
      have hi : first + (n : Int) + (m + 1 : Nat) ≤ maxValue := by omega
      simp [Geometry.fields, Geometry.atom, Fields.append, StringReader.fields, Fields.state, Action.update,
        combine, estimate, isArgument, concatenatedFirst, concatenatedLast, Interval.isEmpty, Interval.singleton, used]
      constructor
      · omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        congr 1 <;> omega

end Silver.ScalarFunctions.Initializers.StringReader
