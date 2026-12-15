module

public import Silver.ScalarControlApplicationFootprintFrame

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages PackageBindings ApplicationPackages ApplicationPackageSourceEffects
open ControlBlocks ExpressionFunctions

private theorem scalar_cells (frame : FrameLayout) (i : Nat) :
    globalCells frame [.integer i] = ReadEffects.Footprint.scalarCells frame i := by
  cases place : frame.integers i <;> simp [globalCells, FrameLayout.place, ReadEffects.Footprint.scalarCells, place]

private theorem boolean_cells (frame : FrameLayout) (i : Nat) :
    globalCells frame [.boolean i] = ReadEffects.Footprint.booleanCells frame i := by
  cases place : frame.booleans i <;> simp [globalCells, FrameLayout.place, ReadEffects.Footprint.booleanCells, place]

private theorem assignment_target {file ctx catalog frame prior r model bodies scan rhs}
    (env : FootprintFrame ctx catalog frame prior) (source : Assignments.At file ctx r model bodies scan rhs) :
    ∀ cell ∈ globalCells frame [ScalarProcedures.targetCell (functionAssignmentTarget file.prefixBytes ctx scan)],
      cell ∈ catalog.library.effectCells (Assignments.writeReads file.prefixBytes ⟨ctx, catalog, none⟩ scan.position rhs).stateReads := by
  let text := file.prefixBytes
  let first := skipAt text scan.position
  let after := nameAfter text first
  cases source with
  | integer named _ _ =>
    let i := scalarTarget text ctx scan.position
    have bound : i ≤ ctx.scalarNames.length := ScalarExpression.lookup_bound ..
    have live : 0 < i ∧ i ≤ ctx.scalarNames.length := ⟨Nat.pos_of_ne_zero named, bound⟩
    have q := scalarLookupFrom_qualifier (text := text) (names := ctx.scalarNames)
      (count := ctx.scalarNames.length) (qualifierFirst := 0) (qualifierAfter := 0)
      (first := first) (after := after) (index := i) rfl named
    have bare : (ScalarExpression.binding ctx.scalarNames i).qualifierFirst = 0 := by simpa [QualifiedNames.qualifierMatches] using q
    rw [functionAssignmentTarget, ite_eq_left named]
    change ∀ cell ∈ globalCells frame [.integer i], cell ∈ catalog.library.effectCells _
    rw [scalar_cells]
    intro cell member
    have read := env.projection.integerSlot i cell member
    simpa only [ReadEffects.scalarRead, ite_eq_left live, bare, ne_eq, not_true_eq_false, decide_false,
      Assignments.writeReads] using read
  | boolean zero _ named _ =>
    let i := booleanTarget text ctx scan.position
    have found : BooleanBindings.lookup text ctx.booleanNames first after = i := by
      change BooleanBindings.lookup _ _ _ _ = if scalarTarget text ctx scan.position ≠ 0 then 0 else _
      rw [zero, ite_eq_right (not_not_intro rfl)]
    have bound : i ≤ ctx.booleanNames.length := found ▸ BooleanBindings.lookup_bound ..
    have live : 0 < i ∧ i ≤ ctx.booleanNames.length := ⟨Nat.pos_of_ne_zero named, bound⟩
    have q := booleanLookupFrom_qualifier (text := text) (names := ctx.booleanNames)
      (count := ctx.booleanNames.length) (qualifierFirst := 0) (qualifierAfter := 0)
      (first := first) (after := after) (index := i) found named
    have bare : (BooleanBindings.binding ctx.booleanNames i).qualifierFirst = 0 := by simpa [QualifiedNames.qualifierMatches] using q
    rw [functionAssignmentTarget, ite_eq_right (not_not_intro zero)]
    change ∀ cell ∈ globalCells frame [.boolean i], cell ∈ catalog.library.effectCells _
    rw [boolean_cells]
    intro cell member
    have read := env.projection.booleanSlot i cell member
    simpa only [ReadEffects.booleanRead, ite_eq_left live, bare, ne_eq, not_true_eq_false, decide_false,
      Assignments.writeReads] using read

attribute [local irreducible] ReadEffects.complete PackageBindings.stateUnion Metadata.effectCells

theorem basic_coverage {file ctx catalog static lengths before item after frame prior}
    (env : FootprintFrame ctx catalog frame prior)
    (source : Statements.StepAt file ctx catalog static lengths before item after) :
    MaskCoverage catalog.library (masks before) (item.footprint frame prior) (masks after) := by
  cases source with
  | null => exact MaskCoverage.empty _ _
  | reject source =>
    change MaskCoverage _ _ _ ⟨after.reads, after.writes, after.directCallees⟩
    rw [source.stateMasks.1, source.stateMasks.2, source.callees]
    exact MaskCoverage.empty _ _
  | arrayAssignment _ _ original _ _ _ =>
    have named := original.present
    simp [arrayTarget, env.closed.noArrays, ArrayBindings.lookup, ArrayBindings.lookupFrom] at named
  | textAssignment original _ =>
    obtain ⟨_, checked, _⟩ := original.checked
    obtain ⟨_, _, _, _, impure, _⟩ := TextAssignment.Payload.checked checked
    exact False.elim (Bool.false_ne_true (impure.symm.trans env.closed.pure))
  | output original _ _ _ =>
    change MaskCoverage _ _ _ ⟨after.reads, after.writes, after.directCallees⟩
    rw [original.checked.2.2.1, original.checked.2.2.2.1]
    exact Masks.addReads env.capacity _ _ _ (env.projection.output_projection _ _)
  | @assignment rhs _ _ original _ _ _ _ accepted progress =>
    let text := file.prefixBytes
    let raw := rhs.finish text ctx catalog before
    change (rhs.scan text ctx before.scan).position ≠ 0 at accepted
    have scan : raw.scan = rhs.scan text ctx before.scan := by
      unfold raw Assignments.Rhs.finish
      rw [ite_eq_right accepted]
    have forward : before.scan.position < (bodyToken text raw.scan (.symbol ";")).position := by rwa [scan]
    rw [show Basic.finish text before raw = {raw with scan := bodyToken text raw.scan (.symbol ";")} from ite_eq_right (Nat.not_le_of_gt forward)]
    change MaskCoverage _ (masks before) _ (masks raw)
    dsimp only [raw]
    rw [Assignments.Rhs.finish, ite_eq_right accepted]
    let origin : ReadEffects.Context := ⟨ctx, catalog, none⟩
    exact Masks.addEffects env.capacity (masks before) (ReadEffects.complete origin rhs.expression.term rhs.expression.nested).stateReads
      (Assignments.writeReads text origin before.scan.position rhs).stateReads
      ⟨env.projection.complete_projection rhs.expression.term rhs.expression.nested, assignment_target env original⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
