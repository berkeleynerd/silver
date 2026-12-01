module

public import Silver.ScalarProcedureCallNativeFlow
public import Silver.ScalarProcedureCallNativeWrites

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings Packages ApplicationPackageFrameLayout

private theorem RowsAt.written_row {s read id after first last before order entries finish}
    (source : RowsAt s read id after first last before order entries finish) :
    ∀ r ∈ entries, ∃ b, RowAt s read id after first last b r.ordinal r := by
  induction source with
  | done => simp
  | @next b ordinal more tail row final original rest ih =>
    intro r member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨b, original.written ▸ original⟩
    · exact ih r later

theorem CallAt.selected_slot {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) {r} (written : r ∈ entries) :
    r.selection.formal ∈ c.slots := by
  obtain ⟨_, row⟩ := source.traversal.written_row r written
  have ordinal := List.mem_map_of_mem (f := Written.ordinal) written
  rw [source.traversal.ordinals] at ordinal
  have window := source.opening.window ordinal
  have selected := association_slot ⟨window.2.1, window.2.2.1⟩ (row.selected ▸ row.nonzero)
  rw [← row.selected] at selected
  change r.selection.formal ∈ List.range' c.item.formalFirst c.item.count
  have count : 0 < c.item.count := by
    obtain ⟨_, less, _⟩ := List.mem_range'.mp ordinal
    omega
  unfold Invocation.lastSlot at selected
  exact List.mem_range'.mpr ⟨r.selection.formal - c.item.formalFirst, by omega, by omega⟩

private theorem hidden_size (info : Metadata) (typed : info.Typed) (id : Identity) :
    info.states.length ≤ (id.hiddenWrites info).length := by
  rcases typed with ⟨_, _, _, _, capacity, _, _, _, _, _, routines, _⟩
  cases id with
  | localProcedure => simpa [Identity.hiddenWrites, emptyStateSet] using capacity
  | libraryProcedure i =>
    by_cases inside : i - 1 < info.routines.length
    · have row := routines _ (List.getElem_mem inside)
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, writes⟩ := row
      simpa only [Identity.hiddenWrites, Metadata.routineAt, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem inside, Option.getD_some, writes] using capacity
    · simp [Identity.hiddenWrites, Metadata.routineAt, List.getD_eq_getElem?_getD, Nat.le_of_not_gt inside,
        emptyStateSet, capacity]

/-- In an accepted call, every set bit came from the original hidden write mask
or from a writable actual stored in its selected formal slot. -/
theorem CallAt.output_bit {c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) (typed : c.site.catalog.library.Typed)
    {state : Nat} (positive : 0 < state) (active : state ≤ c.site.catalog.library.states.length) :
    parsed.writes.get state = true ↔ (c.id.hiddenWrites c.site.catalog.library).get state = true ∨
      ∃ i ∈ c.slots, (parsed.rows i).state = state := by
  have initial : start.writes = c.id.hiddenWrites c.site.catalog.library := by cases source.opening <;> rfl
  have inside : state ≤ start.writes.length := initial ▸ Nat.le_trans active (hidden_size _ typed c.id)
  rw [source.traversal.write_bit positive inside, initial]
  apply or_congr_right
  constructor
  · rintro ⟨r, hit, assigned⟩
    exact ⟨r.selection.formal, source.selected_slot hit, (source.traversal.installed r hit) ▸ assigned⟩
  · rintro ⟨i, member, assigned⟩
    obtain ⟨r, hit, selected, installed, _⟩ := source.formals member
    exact ⟨r, hit, installed ▸ assigned⟩

/-- The physical write set has the same members as the callee's hidden writes
plus explicit targets placed in the original caller's layout. -/
theorem CallAt.write_cells {file bodies c read start parsed entries checked result}
    (source : CallAt c read start parsed entries checked result) (typed : c.site.catalog.library.Typed)
    (enabled : c.site.catalog.role = .main ∨ c.site.catalog.role = .packageRoutine)
    {p : ProcedureCall.Payload} (args : ArgumentsAt file bodies c parsed.rows c.slots p.inputs p.outputs)
    (bound : Nat) (cell : Cell) :
    cell ∈ c.site.catalog.library.effectCells parsed.writes ↔ cell ∈
      p.allWrites (layout bound c.site.catalog.library c.site.ctx)
        (c.site.catalog.library.effectCells (c.id.hiddenWrites c.site.catalog.library)) := by
  let info := c.site.catalog.library
  have atState (i : Nat) (positive : 0 < i) (active : i ≤ info.states.length) :
      (info.stateAt i).cell i ∈ info.effectCells parsed.writes ↔
        (info.stateAt i).cell i ∈ p.allWrites (layout bound info c.site.ctx) (info.effectCells (c.id.hiddenWrites info)) := by
    rw [info.effectCells_index positive active, source.output_bit typed positive active, ProcedureCall.Payload.allWrites,
      List.mem_append, info.effectCells_index positive active]
    exact or_congr_right (args.writes enabled bound positive)
  constructor
  · intro written
    obtain ⟨offset, active, _, same⟩ := (info.mem_effectCells _ _).mp written
    rw [same] at written ⊢
    exact (atState (offset + 1) (by omega) (by omega)).mp written
  · intro written
    have state : ∃ i, 0 < i ∧ i ≤ info.states.length ∧ cell = (info.stateAt i).cell i := by
      rcases List.mem_append.mp written with hidden | explicit
      · obtain ⟨offset, active, _, same⟩ := (info.mem_effectCells _ _).mp hidden
        exact ⟨offset + 1, by omega, by omega, same⟩
      · obtain ⟨_, _, placed⟩ := globalCells_mem.mp explicit
        exact layout_global_state placed
    obtain ⟨i, positive, active, same⟩ := state
    rw [same] at written ⊢
    exact (atState i positive active).mpr written

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
