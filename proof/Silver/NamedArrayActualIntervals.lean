module

public import Silver.NamedArrayParameters

@[expose] public section

namespace Silver.NamedArrayParameters
open Integer

/-- A whole-array actual copies the caller's cells. A captured cell may
have a narrower interval than the component subtype observed by the callee. -/
def componentIntervalsFit (source : ArrayDescriptor) (ranges : Ranges) : Bool :=
  source.allCells fun cell => (ranges cell).any (·.included source.componentBounds)

theorem componentIntervalsFit_of_full {source : ArrayDescriptor} {ranges : Ranges}
    (full : source.componentRanges ranges = true) : componentIntervalsFit source ranges = true := by
  apply (ArrayDescriptor.allCells_iff ..).mpr
  intro cell inside
  have exactBounds := of_decide_eq_true ((ArrayDescriptor.allCells_iff ..).mp full cell inside)
  simp [exactBounds, Interval.included]

theorem capture_of_component_intervals {domain : Domain} {identity : Nat} {source : ArrayDescriptor}
    {ranges : Ranges} {store : Store} (matched : domain.Matches identity source)
    (within : componentIntervalsFit source ranges = true) (fits : Integer.Fits ranges store) :
    domain.Contains (capture identity source store) := by
  apply capture_contains matched
  intro index inside
  have cell := (ArrayDescriptor.allCells_iff ..).mp within _ (source.address_within inside)
  cases found : ranges (source.address index) with
  | none => simp [found] at cell
  | some bounds =>
    have included : bounds.included source.componentBounds = true := by
      simpa only [found, Option.any_some] using cell
    exact Interval.included_sound included (fits _ _ found)

theorem singleton_integer_array_actual :
    let domain : Domain := ⟨1, .singleton 1, .full⟩
    let source := domain.atBase (scalarLimit + 1)
    let ranges := Integer.put Integer.emptyRanges source.base (some (.singleton 1))
    domain.Matches 1 source ∧ componentIntervalsFit source ranges = true ∧ source.componentRanges ranges = false := by
  decide

end Silver.NamedArrayParameters
