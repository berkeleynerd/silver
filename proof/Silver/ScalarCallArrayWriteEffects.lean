module

public import Silver.ScalarCallArrayWritePayload

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
open Packages

/-- Every possible component destination, using the original array bounds.
The selected index is computed before mutation and must lie in this list. -/
def Payload.targets (p : Payload) : List ScalarProcedures.Cell :=
  (List.range (p.item.bounds.upper - p.item.bounds.lower + 1).toNat).map fun (offset : Nat) =>
    ScalarProcedures.targetCell (p.target (p.item.bounds.lower + (offset : Int)))

theorem Payload.target_member {p : Payload} {index : Int} (inside : p.item.bounds.Contains index) :
    ScalarProcedures.targetCell (p.target index) ∈ p.targets := by
  have low := inside.1
  have high := inside.2
  have bounded : (index - p.item.bounds.lower).toNat <
      (p.item.bounds.upper - p.item.bounds.lower + 1).toNat := by omega
  have same : p.item.bounds.lower + ((index - p.item.bounds.lower).toNat : Int) = index := by omega
  exact List.mem_map.mpr ⟨_, List.mem_range.mpr bounded, by rw [same]⟩

theorem Payload.evaluation_target {p : Payload} {caller bodies state target value}
    (ran : p.evaluate caller bodies state = some (target, value)) :
    ScalarProcedures.targetCell target ∈ p.targets := by
  obtain ⟨indexValue, _, next⟩ := Option.bind_eq_some_iff.mp ran
  cases indexValue with
  | boolean | array => contradiction
  | integer index =>
    dsimp only at next
    split at next
    · rename_i inside
      obtain ⟨result, _, done⟩ := Option.bind_eq_some_iff.mp next
      have targetEq := congrArg Prod.fst (Option.some.inj done)
      change p.target index = target at targetEq
      rw [← targetEq]
      exact p.target_member inside
    · contradiction

def Payload.footprint (p : Payload) (layout : FrameLayout) (prior : ExpressionFunctions.Prefix) : Effects :=
  ⟨ReadEffects.Footprint.complete layout prior.reads p.subscript.value.term p.subscript.value.nested ++
      ReadEffects.Footprint.complete layout prior.reads p.value.value.term p.value.value.nested,
    globalCells layout p.targets⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ArrayWrite
