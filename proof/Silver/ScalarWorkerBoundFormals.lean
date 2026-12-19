module

public import Silver.ScalarWorkerBoundMetadata
public import Silver.ScalarWorkerBoundSequence

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission

open PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageDeclarations
open ScalarFunctions.Initializers.MainPhysical.Application StaticTasks DeclarationOrder

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

namespace Inventory

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

private theorem added_helper :
    a.original.spec.info.routines.length = 3 ∧
    Added a.original.spec.info a.original.spec.exports.position a.original.toStart.signature
      (a.original.toStart.signature.info.routineAt 4) := by
  obtain ⟨r, added⟩ := DeclarationOrder.helper a.prefix
  have length : a.prefix.signature.info.routines.length = 4 := (roles a).1.routineCount
  rw [added.rows, List.length_append, List.length_singleton] at length
  have before : a.prefix.spec.info.routines.length = 3 := by omega
  have last : a.prefix.signature.info.routineAt 4 = r := by
    unfold Metadata.routineAt
    rw [added.rows, show 4 - 1 = a.prefix.spec.info.routines.length from before.symm]
    simp [List.getD_eq_getElem?_getD]
  exact ⟨before, last.symm ▸ added⟩

theorem helper_spec_end :
    (a.original.finalInfo.routineAt 4).specAfter = a.original.toStart.signature.header.position :=
  (congrArg Routine.specAfter (a.routine_declaration 4)).trans a.added_helper.2.stop

theorem helper_before (w : ScalarReader.Worker) (mem : w ∈ a.original.workers) :
    let info := a.original.finalInfo
    (info.routineAt 4).specName.after ≤ w.declaration.first ∧
      (info.routineAt 4).bodyAfter ≤ w.completion.first := by
  have before := (a.declaration_origin w mem).2
  rw [← a.helper_spec_end] at before
  exact ⟨Nat.le_trans (Nat.le_of_lt (a.routine_span 4 (by decide) (by decide)).after) before,
    a.worker_after_helper w mem⟩

theorem after_protected (w : ScalarReader.Worker) (mem : w ∈ a.original.workers) :
    a.original.finalInfo.protectedSpecEnd.after ≤ w.declaration.first := by
  obtain ⟨history⟩ := a.prefix.declaration
  have start := (BoundMetadata.declaration_fields a.original.entered history a.original.present).2
  have first : (a.original.finalInfo.routineAt 4).specFirst =
      (a.original.toStart.signature.info.routineAt 4).specFirst := by
    have eq := congrArg Routine.specFirst (a.routine_declaration 4)
    exact eq
  have declared := (a.routine_span 4 (by decide) (by decide)).spec
  simp only [inUnit, decide_eq_true_eq] at declared
  have last := (a.declaration_origin w mem).2
  rw [← a.helper_spec_end] at last
  rw [a.closing]
  exact Nat.le_trans start (Nat.le_trans a.added_helper.2.start
    (Nat.le_trans (Nat.le_of_eq first.symm) (Nat.le_trans (Nat.le_of_lt declared.2.1) last)))

private theorem selected {info : Metadata} {rows : List Routine} {item : Routine}
    (eq : info.routines = rows ++ [item]) {i : Nat} (bound : i - 1 < rows.length) :
    info.routineAt i = rows[i-1] := by
  unfold Metadata.routineAt
  rw [eq, List.getD_eq_getElem?_getD, List.getElem?_append_left bound,
    List.getElem?_eq_getElem bound]
  rfl

private theorem action_order :
    (a.original.finalInfo.routineAt 2).specAfter ≤ (a.original.finalInfo.routineAt 3).specFirst := by
  obtain ⟨length, added⟩ := a.added_helper
  have rows := protected_rows a.prefix
  have low : 1 < a.original.spec.info.routines.length := by omega
  have high : 2 < a.original.spec.info.routines.length := by omega
  have pair := List.pairwise_iff_getElem.mp rows.order 1 2 low high (by decide)
  have prev : (a.original.finalInfo.routineAt 2).specAfter =
      (a.original.toStart.signature.info.routineAt 2).specAfter := by
    have eq := congrArg Routine.specAfter (a.routine_declaration 2)
    exact eq
  have next : (a.original.finalInfo.routineAt 3).specFirst =
      (a.original.toStart.signature.info.routineAt 3).specFirst := by
    have eq := congrArg Routine.specFirst (a.routine_declaration 3)
    exact eq
  rw [prev, next, selected added.rows (i := 2) low, selected added.rows (i := 3) high]
  exact pair

private theorem formal_window (i : Nat) (positive : 1 ≤ i) (bounded : i ≤ 3) :
    let info := a.original.finalInfo
    (info.routineAt (i+1)).specName.after ≤ (info.parameterAt i).specName.first ∧
      (info.parameterAt i).specName.after ≤ (info.routineAt (i+1)).specAfter := by
  let info := a.original.toStart.signature.info
  let item := info.routineAt (i+1)
  have signatures := a.original.roles
  simp only [Admission.signatures, Bool.and_eq_true] at signatures
  have valid := List.all_eq_true.mp signatures.1.1.1.1.2 i (by simp; omega)
  simp only [slot, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at valid
  have first : item.formalFirst = i := valid.2.2.1
  have count : item.count = 1 := valid.2.2.2.1
  have length : info.routines.length = 4 := (roles a).1.routineCount
  have atRow : item ∈ info.routines := by
    have inside : i < info.routines.length := by omega
    simp only [item, Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem inside, Option.getD_some]
    exact List.getElem_mem inside
  have window : Window info.parameters item.formalFirst item.specName.after item.specAfter := by
    have added := a.added_helper.2
    change item ∈ a.original.toStart.signature.info.routines at atRow
    rw [added.rows] at atRow
    rcases List.mem_append.mp atRow with old | last
    · exact ((protected_rows a.prefix).single item old count).extend added.params
    · have equal := List.mem_singleton.mp last
      rw [equal] at count ⊢
      exact added.single count
  rw [first] at window
  have rn : (a.original.finalInfo.routineAt (i+1)).specName = item.specName := by
    have eq := congrArg Routine.specName (a.routine_declaration (i+1))
    exact eq
  have ra : (a.original.finalInfo.routineAt (i+1)).specAfter = item.specAfter := by
    have eq := congrArg Routine.specAfter (a.routine_declaration (i+1))
    exact eq
  have fn : (a.original.finalInfo.parameterAt i).specName = (info.parameterAt i).specName := by
    have eq := congrArg Formal.specName (a.parameter_declaration i)
    exact eq
  dsimp only
  rw [rn, ra, fn]
  exact ⟨window.first, window.after⟩

/-- Each shared formal belongs to its own preceding signature. These
bounds use the source occurrence of the next operation, the protected
closing identifier or a task declaration, as checked by both report views. -/
theorem formal_bounds (w : ScalarReader.Worker) (mem : w ∈ a.original.workers)
    (i : Nat) (positive : 1 ≤ i) (bounded : i ≤ 3) :
    let info := a.original.finalInfo
    let arg := info.parameterAt i
    (info.routineAt (i+1)).specName.after ≤ arg.specName.first ∧
    validName (metadataText (sources.pool.take sources.used)) arg.specName = true ∧
    arg.specName.after ≤ (if i = 1 then (info.routineAt 3).specName.first
      else if i = 2 then info.protectedSpecEnd.first else w.declaration.first) := by
  obtain ⟨first, last⟩ := a.formal_window i positive bounded
  refine ⟨first, (a.parameter_site i positive bounded).1, Nat.le_trans last ?_⟩
  rcases (show i = 1 ∨ i = 2 ∨ i = 3 from by omega) with rfl | rfl | rfl
  · exact Nat.le_trans a.action_order (a.routine_span 3 (by decide) (by decide)).first
  · exact a.before_protected_end 3 (by decide) (by decide)
  · exact Nat.le_trans (Nat.le_of_eq a.helper_spec_end) (a.declaration_origin w mem).2

end Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
