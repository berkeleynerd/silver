module

public import Silver.ScalarProcedureCallNativeArguments
public import Silver.ScalarCallReadEffectFrames
public import Silver.ApplicationPackageProcedureTargetCells

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
open Compose Predicate PackageBindings ScalarReadEffects ApplicationPackages ApplicationPackageFrameLayout Packages

theorem RowsAt.write_bit {s read id after first last before order entries finish} (source : RowsAt s read id after first last before order entries finish)
    {state : Nat} (positive : 0 < state) (inside : state ≤ before.writes.length) :
    finish.writes.get state = true ↔ before.writes.get state = true ∨ ∃ r ∈ entries, r.actual.state = state := by
  induction source with
  | done => simp
  | @next b _ _ tail r final _ _ ih =>
    have same : (b.install r).writes.length = b.writes.length := ApplicationPackageCalls.markState_length ..
    rw [ih (same ▸ inside)]
    change (ApplicationPackageCalls.markState b.writes r.actual.state).get state = true ∨ _ ↔ _
    rw [ApplicationPackageCalls.markState_bit _ _ _ positive inside]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

private theorem scalar_bare {s : Site} {p slot : Nat}
    (found : scalarTarget s.text.bytes s.ctx p = slot) (present : slot ≠ 0) :
    (ScalarExpression.binding s.ctx.scalarNames slot).qualifierFirst = 0 := by
  have bare := scalarLookupFrom_qualifier (count := s.ctx.scalarNames.length) (qualifierFirst := 0) (qualifierAfter := 0)
    (first := skipAt s.text.bytes p) (after := nameAfter s.text.bytes (skipAt s.text.bytes p)) found present
  simpa [QualifiedNames.qualifierMatches] using bare

private theorem boolean_bare {s : Site} {p slot : Nat}
    (found : booleanTarget s.text.bytes s.ctx p = slot) (present : slot ≠ 0) :
    (BooleanBindings.binding s.ctx.booleanNames slot).qualifierFirst = 0 := by
  unfold booleanTarget at found
  dsimp only at found
  split at found
  · exact False.elim (present found.symm)
  · have bare := booleanLookupFrom_qualifier (count := s.ctx.booleanNames.length) (qualifierFirst := 0) (qualifierAfter := 0)
        (first := skipAt s.text.bytes p) (after := nameAfter s.text.bytes (skipAt s.text.bytes p)) found present
    simpa [QualifiedNames.qualifierMatches] using bare

private theorem target_kind {s : Site} {p f} (found : (s.target p f).after ≠ 0) :
    let t := s.target p f
    (t.scalar ≠ 0 ∧ scalarTarget s.text.bytes s.ctx p = t.scalar) ∨
      (t.scalar = 0 ∧ t.flag ≠ 0 ∧ booleanTarget s.text.bytes s.ctx p = t.flag) := by
  unfold Site.target procedureTargetActual at found ⊢
  dsimp only at found ⊢
  split at found
  · exact False.elim (found rfl)
  · rename_i named
    rw [ite_eq_right named]
    split at found
    · rename_i kind
      rw [ite_eq_left kind]
      split at found
      · exact False.elim (found rfl)
      · rename_i accepted
        rw [ite_eq_right accepted]
        exact Or.inl ⟨(not_or.mp accepted).1, rfl⟩
    · rename_i kind
      rw [ite_eq_right kind]
      split at found
      · exact False.elim (found rfl)
      · rename_i accepted
        rw [ite_eq_right accepted]
        exact Or.inr ⟨rfl, (not_or.mp accepted).1, rfl⟩

/-- A selected writable scalar is an active unqualified row of the appropriate kind. -/
theorem WritableAt.bare_cell {s : Site} {f row} (original : WritableAt s f row) :
    match ScalarProcedures.targetCell (procedureTargetIdentity s.ctx row.target) with
    | .integer i => (0 < i ∧ i ≤ s.ctx.scalarNames.length) ∧ (ScalarExpression.binding s.ctx.scalarNames i).qualifierFirst = 0
    | .boolean i => (0 < i ∧ i ≤ s.ctx.booleanNames.length) ∧ (BooleanBindings.binding s.ctx.booleanNames i).qualifierFirst = 0 := by
  have positive := original.target ▸ original.accepted
  have selected := target_kind positive
  have bounds := procedureTargetActual_bounds s.text.bytes s.ctx row.first s.before.scan.facts f
  change (s.target row.first f).scalar ≤ s.ctx.scalarNames.length ∧ (s.target row.first f).flag ≤ s.ctx.booleanNames.length at bounds
  rw [← original.target] at bounds selected
  rcases selected with ⟨scalar, found⟩ | ⟨missing, flag, found⟩
  · rw [procedureTargetIdentity, ite_eq_right scalar]
    exact ⟨⟨Nat.pos_of_ne_zero scalar, bounds.1⟩, scalar_bare (s := s) found scalar⟩
  · rw [procedureTargetIdentity, ite_eq_left missing]
    exact ⟨⟨Nat.pos_of_ne_zero flag, bounds.2⟩, boolean_bare (s := s) found flag⟩

private def packCell (k : ScalarKind) (i : Nat) : Cell := match k with | .integer => .integer i | .boolean => .boolean i

private def asPlace (k : ScalarKind) : Address → Place
  | .global i => .global (packCell k i)
  | .local i => .local (packCell k i)

private theorem physical_global (info : Metadata) (k : ScalarKind) (row : Row) (bare : row.qualifierFirst = 0)
    {state : Nat} (positive : 0 < state) :
    privateStateOf info (rowWatch row k) = state ↔ asPlace k (rowAddress info k row) = .global ((info.stateAt state).cell state) := by
  rw [← stateIndex_private info k row bare]
  unfold rowAddress
  cases found : stateIndex info k row with
  | none => simp [asPlace, Ne.symm (Nat.ne_of_gt positive)]
  | some i =>
    have typed := (stateIndex_some found).2.2.2.1
    cases k <;> cases desired : (info.stateAt state).kind <;>
      simp [asPlace, packCell, PackageBindings.StateDeclaration.cell, desired] <;> rintro rfl <;> simp_all

theorem WritableAt.state_cell {s : Site} {f row} (original : WritableAt s f row)
    (enabled : s.catalog.role = .main ∨ s.catalog.role = .packageRoutine)
    (sourceBound : Nat) {state : Nat} (positive : 0 < state) :
    row.state = state ↔ (layout sourceBound s.catalog.library s.ctx).place
      (ScalarProcedures.targetCell (procedureTargetIdentity s.ctx row.target)) = .global ((s.catalog.library.stateAt state).cell state) := by
  let e : ReadEffects.Context := ⟨s.ctx, s.catalog, none⟩
  have valid := original.accepted
  rw [original.target] at valid
  have kind := target_kind valid
  have bounds := procedureTargetActual_bounds s.text.bytes s.ctx row.first s.before.scan.facts f
  change (s.target row.first f).scalar ≤ s.ctx.scalarNames.length ∧ (s.target row.first f).flag ≤ s.ctx.booleanNames.length at bounds
  rw [← original.target] at kind bounds
  rw [original.state, Site.privateId, ite_eq_left enabled, original.object]
  rcases kind with ⟨scalar, found⟩ | ⟨missing, flag, found⟩
  · have selected := scalar_bare (s := s) found scalar
    have physical := physical_global s.catalog.library .integer (ReadEffects.scalarRow e row.target.scalar) selected positive
    have inside : 0 < row.target.scalar ∧ row.target.scalar ≤ (scalarRows s.ctx).length :=
      ⟨Nat.pos_of_ne_zero scalar, by simpa [scalarRows] using bounds.1⟩
    have position : (layout sourceBound s.catalog.library s.ctx).integers row.target.scalar =
        rowAddress s.catalog.library .integer (ReadEffects.scalarRow e row.target.scalar) := by
      change slotAddress sourceBound s.catalog.library .integer (scalarRows s.ctx) row.target.scalar = _
      unfold slotAddress
      rw [ite_eq_left inside]
      exact congrArg (rowAddress s.catalog.library .integer) (ReadEffects.scalarRows_get e _)
    rw [watched, ite_eq_right original.accepted, ite_eq_left scalar, procedureTargetIdentity, ite_eq_right scalar]
    change _ ↔ asPlace .integer ((layout sourceBound s.catalog.library s.ctx).integers row.target.scalar) = _
    rw [position]
    exact physical
  · have selected := boolean_bare (s := s) found flag
    have physical := physical_global s.catalog.library .boolean (ReadEffects.booleanRow e row.target.flag) selected positive
    have inside : 0 < row.target.flag ∧ row.target.flag ≤ (booleanRows s.ctx).length :=
      ⟨Nat.pos_of_ne_zero flag, by simpa [booleanRows] using bounds.2⟩
    have position : (layout sourceBound s.catalog.library s.ctx).booleans row.target.flag =
        rowAddress s.catalog.library .boolean (ReadEffects.booleanRow e row.target.flag) := by
      change slotAddress sourceBound s.catalog.library .boolean (booleanRows s.ctx) row.target.flag = _
      unfold slotAddress
      rw [ite_eq_left inside]
      exact congrArg (rowAddress s.catalog.library .boolean) (ReadEffects.booleanRows_get e _)
    rw [watched, ite_eq_right original.accepted, ite_eq_right (not_not_intro missing), ite_eq_left flag,
      procedureTargetIdentity, ite_eq_left missing]
    change _ ↔ asPlace .boolean ((layout sourceBound s.catalog.library s.ctx).booleans row.target.flag) = _
    rw [position]
    exact physical

theorem ArgumentsAt.writes {file bodies c table order inputs outputs}
    (args : ArgumentsAt file bodies c table order inputs outputs)
    (enabled : c.site.catalog.role = .main ∨ c.site.catalog.role = .packageRoutine)
    (bound : Nat) {state : Nat} (positive : 0 < state) :
    (∃ i ∈ order, (table i).state = state) ↔ (c.site.catalog.library.stateAt state).cell state ∈
      globalCells (layout bound c.site.catalog.library c.site.ctx) (outputs.map ScalarProcedures.targetCell) := by
  induction args with
  | nil => simp [globalCells]
  | @cons i order arg target inputs outputs entry tail ih =>
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    cases entry with
    | expression _ _ zero _ _ => simpa [zero, Ne.symm (Nat.ne_of_gt positive)] using ih
    | output _ origin _ =>
      rw [origin.state_cell enabled bound positive, ih]
      simp [globalCells_mem]
    | inputOutput _ origin _ =>
      rw [origin.state_cell enabled bound positive, ih]
      simp [globalCells_mem]

end Silver.ScalarFunctions.Occurrence.Mixed.ProcedureCallNative
