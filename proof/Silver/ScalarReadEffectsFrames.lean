module

public import Silver.ScalarReadEffects
public import Silver.ApplicationPackageFrameLayout

@[expose] public section

namespace Silver.ScalarReadEffects
open PackageBindings ApplicationPackageFrameLayout

def rowWatch (row : Row) (kind : ScalarKind) : WatchedObject :=
  some (⟨row.first, row.after⟩, kind)

theorem stateMatches_row (info : Metadata) (kind : ScalarKind) (row : Row) (offset : Nat)
    (unqualified : row.qualifierFirst = 0) :
    ApplicationPackageFrameLayout.stateMatches info kind row offset =
      stateMatches (info.stateAt (offset + 1)) (rowWatch row kind) := by
  cases selected : info.stateAt (offset + 1) with
  | mk name stateKind typeName typeIdentity bounds initial first after boolean =>
    cases name
    simp [ApplicationPackageFrameLayout.stateMatches, stateMatches, rowWatch, selected,
      unqualified, eq_comm, and_comm]

/-- The frame layout and native reader select exactly the same first raw
declaration, including duplicated spans and either scalar kind. -/
theorem stateIndex_private (info : Metadata) (kind : ScalarKind) (row : Row)
    (unqualified : row.qualifierFirst = 0) :
    (stateIndex info kind row).getD 0 = privateStateOf info (rowWatch row kind) := by
  unfold stateIndex
  cases found : (List.range info.states.length).find?
      (ApplicationPackageFrameLayout.stateMatches info kind row) with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    apply privateStateOf_unique info (rowWatch row kind) 0 (Nat.zero_le _)
    simp only [↓reduceIte]
    intro slot positive bounded
    have absent := List.find?_eq_none.mp found (slot - 1) (List.mem_range.mpr (by omega))
    rw [stateMatches_row info kind row _ unqualified] at absent
    simpa only [Nat.sub_add_cancel positive, Bool.not_eq_true, Bool.not_eq_true'] using absent
  | some offset =>
    obtain ⟨matchBit, active, earlier⟩ := List.find?_range_eq_some.mp found
    have bound := List.mem_range.mp active
    simp only [Option.map_some, Option.getD_some]
    apply privateStateOf_unique info (rowWatch row kind) (offset + 1) (by omega)
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
    refine ⟨by rwa [← stateMatches_row info kind row offset unqualified], ?_⟩
    intro slot positive smaller
    have absent := earlier (slot - 1) (by omega)
    rw [stateMatches_row info kind row _ unqualified] at absent
    simpa only [Nat.sub_add_cancel positive, Bool.not_eq_true, Bool.not_eq_true'] using absent

theorem qualified_stateIndex (info : Metadata) (kind : ScalarKind) (row : Row)
    (qualified : row.qualifierFirst ≠ 0) : stateIndex info kind row = none := by
  have noMatch : (List.range info.states.length).find?
      (ApplicationPackageFrameLayout.stateMatches info kind row) = none := by
    apply List.find?_eq_none.mpr
    intro offset _
    simp [ApplicationPackageFrameLayout.stateMatches, qualified]
  simp only [stateIndex, noMatch, Option.map_none]

theorem rowAddress_global {info : Metadata} {kind : ScalarKind} {row : Row}
    (unqualified : row.qualifierFirst = 0)
    (present : privateStateOf info (rowWatch row kind) ≠ 0) :
    rowAddress info kind row = .global (privateStateOf info (rowWatch row kind)) := by
  have same := stateIndex_private info kind row unqualified
  unfold rowAddress
  cases found : stateIndex info kind row with
  | none => simp only [found, Option.getD_none] at same; exact False.elim (present same.symm)
  | some slot =>
    simp only [found, Option.getD_some] at same
    exact congrArg Packages.Address.global same

/-- A direct object read sets the exact mask bit selected by the semantic
frame, rather than a spelling-based or current-slot approximation. -/
theorem objectRead_frame_bit {info : Metadata} (capacity : info.states.length ≤ maxStates)
    (watch : WatchedObject) (kind : ScalarKind) (row : Row)
    (slot : Nat) (positive : 0 < slot) (bounded : slot ≤ maxStates) :
    (objectRead info watch ⟨row.first, row.after⟩ kind (decide (row.qualifierFirst ≠ 0))).stateReads.get slot =
      decide (stateIndex info kind row = some slot) := by
  rw [objectRead_bit capacity watch ⟨row.first, row.after⟩ kind (decide (row.qualifierFirst ≠ 0)) slot positive bounded]
  by_cases qualified : row.qualifierFirst = 0
  · have same := stateIndex_private info kind row qualified
    simp only [qualified, ne_eq, not_true_eq_false, decide_false, Bool.not_false, Bool.true_and]
    cases found : stateIndex info kind row with
    | none =>
      simp only [found, Option.getD_none] at same
      simp [rowWatch] at same
      simp [← same, Nat.ne_of_gt positive]
    | some value =>
      simp only [found, Option.getD_some, rowWatch] at same
      simp [← same, eq_comm]
  · simp [qualified, qualified_stateIndex info kind row qualified]

end Silver.ScalarReadEffects
