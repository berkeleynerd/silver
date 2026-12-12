module

public import Silver.ScalarCallReadEffects

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.ReadEffects
open ScalarReadEffects PackageBindings ApplicationPackageFrameLayout

def Context.packageReads (ctx : Context) : Prop :=
  ctx.catalog.role = .main ∨ ctx.catalog.role = .packageRoutine ∨ ctx.catalog.role = .protectedAction

def scalarRow (ctx : Context) (slot : Nat) : Row :=
  let row := ScalarExpression.binding ctx.names.scalarNames slot
  ⟨row.first, row.after, row.qualifierFirst, row.qualifierAfter⟩

def booleanRow (ctx : Context) (slot : Nat) : Row :=
  let row := BooleanBindings.binding ctx.names.booleanNames slot
  ⟨row.first, row.after, row.qualifierFirst, row.qualifierAfter⟩

theorem scalar_binding (ctx : Context) (slot : Nat)
    (live : 0 < slot ∧ slot ≤ ctx.names.scalarNames.length) :
    scalarRead ctx slot = bindingRead ctx ⟨(scalarRow ctx slot).first, (scalarRow ctx slot).after⟩
      .integer (decide ((scalarRow ctx slot).qualifierFirst ≠ 0)) := by
  unfold scalarRead
  rw [ite_eq_left live]
  rfl

theorem boolean_binding (ctx : Context) (slot : Nat)
    (live : 0 < slot ∧ slot ≤ ctx.names.booleanNames.length) :
    booleanRead ctx slot = bindingRead ctx ⟨(booleanRow ctx slot).first, (booleanRow ctx slot).after⟩
      .boolean (decide ((booleanRow ctx slot).qualifierFirst ≠ 0)) := by
  unfold booleanRead
  rw [ite_eq_left live]
  rfl

theorem scalarRows_get (ctx : Context) (slot : Nat) :
    (scalarRows ctx.names).getD (slot - 1) {} = scalarRow ctx slot := by
  simp only [scalarRows, scalarRow, ScalarExpression.binding, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ctx.names.scalarNames[slot - 1]? <;> rfl

theorem booleanRows_get (ctx : Context) (slot : Nat) :
    (booleanRows ctx.names).getD (slot - 1) {} = booleanRow ctx slot := by
  simp only [booleanRows, booleanRow, BooleanBindings.binding, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases ctx.names.booleanNames[slot - 1]? <;> rfl

theorem rowAddress_global_iff (info : Metadata) (kind : ScalarKind) (row : Row) (identity : Nat) :
    rowAddress info kind row = .global identity ↔ stateIndex info kind row = some identity := by
  unfold rowAddress
  cases found : stateIndex info kind row <;> simp

theorem binding_frame_bit (ctx : Context) (enabled : ctx.packageReads)
    (capacity : ctx.catalog.library.states.length ≤ maxStates) (kind : ScalarKind) (row : Row)
    (identity : Nat) (positive : 0 < identity) (bounded : identity ≤ maxStates) :
    (bindingRead ctx ⟨row.first,row.after⟩ kind (decide (row.qualifierFirst ≠ 0))).stateReads.get identity =
      decide (rowAddress ctx.catalog.library kind row = .global identity) := by
  simp only [rowAddress_global_iff]
  rcases enabled with role | role | role
  all_goals
    simp only [bindingRead, role]
    exact objectRead_frame_bit capacity ctx.watch kind row identity positive bounded

/-- The same original row selects the runtime frame address and the native
read bit, even when hiding has moved its current scalar-table slot. -/
theorem scalar_frame_bit (ctx : Context) (enabled : ctx.packageReads)
    (capacity : ctx.catalog.library.states.length ≤ maxStates) (bound slot identity : Nat)
    (positive : 0 < identity) (bounded : identity ≤ maxStates) :
    (scalarRead ctx slot).stateReads.get identity =
      decide ((layout bound ctx.catalog.library ctx.names).integers slot = .global identity) := by
  by_cases live : 0 < slot ∧ slot ≤ ctx.names.scalarNames.length
  · rw [scalar_binding ctx slot live, binding_frame_bit ctx enabled capacity _ _ identity positive bounded]
    simp only [layout, slotAddress, show (scalarRows ctx.names).length = ctx.names.scalarNames.length from List.length_map _,
      ite_eq_left live, scalarRows_get]
  · simp only [scalarRead, live, ↓reduceIte, noReads_bit identity positive bounded,
      layout, slotAddress, scalarRows, List.length_map, reduceCtorEq, decide_false]

theorem boolean_frame_bit (ctx : Context) (enabled : ctx.packageReads)
    (capacity : ctx.catalog.library.states.length ≤ maxStates) (bound slot identity : Nat)
    (positive : 0 < identity) (bounded : identity ≤ maxStates) :
    (booleanRead ctx slot).stateReads.get identity =
      decide ((layout bound ctx.catalog.library ctx.names).booleans slot = .global identity) := by
  by_cases live : 0 < slot ∧ slot ≤ ctx.names.booleanNames.length
  · rw [boolean_binding ctx slot live, binding_frame_bit ctx enabled capacity _ _ identity positive bounded]
    simp only [layout, slotAddress, show (booleanRows ctx.names).length = ctx.names.booleanNames.length from List.length_map _,
      ite_eq_left live, booleanRows_get]
  · simp only [booleanRead, live, ↓reduceIte, noReads_bit identity positive bounded,
      layout, slotAddress, booleanRows, List.length_map, reduceCtorEq, decide_false]

theorem scalar_frame_read (ctx : Context) (enabled : ctx.packageReads)
    (capacity : ctx.catalog.library.states.length ≤ maxStates) (bound slot identity : Nat)
    (placed : (layout bound ctx.catalog.library ctx.names).integers slot = .global identity) :
    ScalarProcedures.Cell.integer identity ∈ ctx.catalog.library.effectCells (scalarRead ctx slot).stateReads := by
  have selected : stateIndex ctx.catalog.library .integer (scalarRow ctx slot) = some identity := by
    change slotAddress bound ctx.catalog.library .integer (scalarRows ctx.names) slot = _ at placed
    unfold slotAddress at placed
    split at placed
    · rw [scalarRows_get] at placed
      exact (rowAddress_global_iff ..).mp placed
    · contradiction
  obtain ⟨positive, active, _, kind, _, _⟩ := stateIndex_some selected
  have bit := scalar_frame_bit ctx enabled capacity bound slot identity positive (Nat.le_trans active capacity)
  have member := (ctx.catalog.library.effectCells_index positive active).mpr (by simpa [placed] using bit)
  simpa only [StateDeclaration.cell, kind] using member

theorem boolean_frame_read (ctx : Context) (enabled : ctx.packageReads)
    (capacity : ctx.catalog.library.states.length ≤ maxStates) (bound slot identity : Nat)
    (placed : (layout bound ctx.catalog.library ctx.names).booleans slot = .global identity) :
    ScalarProcedures.Cell.boolean identity ∈ ctx.catalog.library.effectCells (booleanRead ctx slot).stateReads := by
  have selected : stateIndex ctx.catalog.library .boolean (booleanRow ctx slot) = some identity := by
    change slotAddress bound ctx.catalog.library .boolean (booleanRows ctx.names) slot = _ at placed
    unfold slotAddress at placed
    split at placed
    · rw [booleanRows_get] at placed
      exact (rowAddress_global_iff ..).mp placed
    · contradiction
  obtain ⟨positive, active, _, kind, _, _⟩ := stateIndex_some selected
  have bit := boolean_frame_bit ctx enabled capacity bound slot identity positive (Nat.le_trans active capacity)
  have member := (ctx.catalog.library.effectCells_index positive active).mpr (by simpa [placed] using bit)
  simpa only [StateDeclaration.cell, kind] using member

end Silver.ScalarFunctions.Occurrence.ReadEffects
