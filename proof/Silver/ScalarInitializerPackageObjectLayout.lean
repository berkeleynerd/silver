module

public import Silver.ScalarInitializerPackageObjectPrefix
public import Silver.ScalarInitializerPackageFrontier

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageObjectNative
open Compose Predicate ApplicationPackageFrameLayout

/-- Active native rows precede the next declaration. Hiding can compact
their slots, but cannot move their defining source bytes forward. -/
structure RowsBefore (cursor : Nat) (state : ParserState) : Prop where
  scalars : ∀ row ∈ state.scalarNames, row.first < cursor
  booleans : ∀ row ∈ state.booleanNames, row.first < cursor

theorem RowsBefore.mono {cursor next state} (rows : RowsBefore cursor state) (advance : cursor ≤ next) :
    RowsBefore next state :=
  ⟨fun row member => Nat.lt_of_lt_of_le (rows.scalars row member) advance,
    fun row member => Nat.lt_of_lt_of_le (rows.booleans row member) advance⟩

theorem RowsBefore.fresh {cursor state first} (rows : RowsBefore cursor state) (later : cursor ≤ first) :
    (∀ row ∈ state.scalarNames, row.first ≠ first) ∧
      (∀ row ∈ state.booleanNames, row.first ≠ first) := by
  constructor
  · intro row member
    have earlier := rows.scalars row member
    omega
  · intro row member
    have earlier := rows.booleans row member
    omega

theorem RowsBefore.hidden {cursor state text info name} (rows : RowsBefore cursor state)
    (live : (ApplicationPackageFrames.hideOuter text state info name).position ≠ 0) :
    RowsBefore cursor (ApplicationPackageFrames.hideOuter text state info name) := by
  have retained := ApplicationPackageFrames.Native.hideOuter_rows live
  exact ⟨fun row member => rows.scalars row (List.Sublist.subset retained.1 member),
    fun row member => rows.booleans row (List.Sublist.subset retained.2.1 member)⟩

/-- A local defining span lies after all private-state definitions, so the
physical resolver cannot mistake its source identity for a captured cell. -/
theorem local_address {cursor info kind first after}
    (states : ∀ i, 0 < i → i ≤ info.states.length → (info.stateAt i).name.first < cursor)
    (later : cursor ≤ first) :
    rowAddress info kind ⟨first, after, 0, 0⟩ = .local first := by
  unfold rowAddress
  cases found : stateIndex info kind ⟨first, after, 0, 0⟩ with
  | none => rfl
  | some i =>
    have selected := stateIndex_some found
    have before := states i selected.1 selected.2.1
    rw [selected.2.2.2.2.1] at before
    change first < cursor at before
    omega

/-- The actual Integer append preserves source ordering up to the consumed
semicolon, including all untouched Boolean rows. -/
theorem scalar_rows {calls : Calls} {s out : Frame} {cursor next}
    (rows : RowsBefore cursor s.result.object.frame)
    (advance : cursor ≤ next) (written : s.first < next)
    (append : calls.base.appendScalar = fun names row => names ++ [row])
    (read : scalarStep calls s = some out) :
    RowsBefore next out.result.object.frame := by
  dsimp only [scalarStep] at read
  split at read
  · contradiction
  · cases read
    rw [append]
    refine ⟨?_, (rows.mono advance).booleans⟩
    intro row member
    rcases List.mem_append.mp member with old | new
    · exact (rows.mono advance).scalars row old
    · cases List.mem_singleton.mp new
      exact written

theorem boolean_rows {calls : Calls} {s out : Frame} {cursor next}
    (rows : RowsBefore cursor s.result.object.frame)
    (advance : cursor ≤ next) (written : s.first < next)
    (read : booleanStep calls s = some out) :
    RowsBefore next out.result.object.frame := by
  unfold booleanStep at read
  repeat' first | (dsimp only [Bind.bind, Option.bind] at read) | (split at read)
  all_goals try contradiction
  all_goals
    cases read
    refine ⟨(rows.mono advance).scalars, ?_⟩
    intro row member
    rcases List.mem_append.mp member with old | new
    · exact (rows.mono advance).booleans row old
    · cases List.mem_singleton.mp new
      exact written

theorem finish_rows {calls : Calls} {s : Frame} {cursor}
    (rows : RowsBefore cursor s.result.object.frame)
    (accepted : (finish calls s).object.frame.position ≠ 0) :
    RowsBefore cursor (finish calls s).object.frame := by
  dsimp only [finish] at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i live
    rw [ite_eq_right live]
    exact ⟨rows.scalars, rows.booleans⟩

end Silver.ScalarFunctions.Initializers.PackageObjectNative
