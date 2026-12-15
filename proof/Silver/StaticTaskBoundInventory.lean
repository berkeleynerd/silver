module

public import Silver.StaticTaskBoundWorker
public import Silver.StaticTaskBoundMetadata
public import Silver.StaticTaskToolDomain

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open PackageBindings Reader
open ScalarFunctions.Initializers.MainPhysical.Application

/-- The two nested quantifiers in the evidence reader range over the
active entries. The same target may occur in both worker records. -/
structure BoundInventory (text : Text) (info : Metadata) (ws : List Worker) : Prop where
  complete : completeMetadata text info = true
  main : hasMainDeclaration text info = true
  exports : info.exports.length = 0
  parameters : info.parameters.length = 0
  states : info.states.length = info.protectedStateCount
  nonempty : 0 < info.states.length
  routines : info.routines.length = info.protectedRoutineCount
  positive : 1 ≤ info.routines.length
  bounded : info.routines.length ≤ ws.length
  unlocked : info.mainAcquiresProtected = false
  callees : info.mainDirectCallees = emptyRoutineSet
  workers : ∀ w ∈ ws, BoundWorker text info w
  covered : ∀ id, 1 ≤ id → id ≤ info.routines.length →
    (info.routineAt id).kind = .procedure ∧ (info.routineAt id).count = 0 ∧
      ∃ w ∈ ws, w.target = id

namespace Inventory

variable {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
  (a : Inventory ctx sources)

private theorem capacity {ws count} (all : targeted ws count = true) : count ≤ ws.length := by
  have subset : List.range count ⊆ ws.map (fun w => w.target - 1) := by
    intro j member
    obtain ⟨i, found⟩ := targeted_all all (j + 1) (Nat.succ_pos _) (List.mem_range.mp member)
    exact List.mem_map.mpr ⟨ws.get i, List.get_mem _ i, by rw [found, Nat.add_one_sub_one]⟩
  have size : (List.range count).Nodup := List.nodup_range
  simpa only [List.length_range, List.length_map] using size.length_le_of_subset subset

private theorem covered (id : Nat) (positive : 1 ≤ id) (bounded : id ≤ a.original.completed.info.routines.length) :
    (a.original.completed.info.routineAt id).kind = .procedure ∧
    (a.original.completed.info.routineAt id).count = 0 ∧
    ∃ w ∈ a.original.workers, w.target = id := by
  rw [Tool.all_protected] at bounded
  obtain ⟨i, found⟩ := targeted_all a.called id positive bounded
  have item := a.resolved i
  have selected : (a.worker i).target = id := found
  rw [selected] at item
  exact ⟨item.kind, item.arity, a.worker i, List.get_mem _ i, selected⟩

theorem rows (item : Routine) (member : item ∈ a.original.completed.info.routines) :
    item.kind = .procedure ∧ item.count = 0 := by
  obtain ⟨i, bounded, atRow⟩ := List.mem_iff_getElem.mp member
  have same : a.original.completed.info.routineAt (i + 1) = item := by
    simp only [Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem bounded, Option.getD_some, atRow]
  have found := covered a (i + 1) (Nat.succ_pos _) bounded
  rw [same] at found
  exact ⟨found.1, found.2.1⟩

/-- Every pre-file inventory check follows from the original inventory.
In particular, a parameterless call alone would not exclude unused rows.
Coverage gives the arity of every row and the specification reader accounts
for every cell in the shared formal pool. -/
theorem bound :
    BoundInventory ⟨1, sources.pool.take sources.used⟩ a.original.finalInfo a.original.workers := by
  have exports : a.original.completed.info.exports = [] :=
    a.original.declarations.exports.trans a.original.noExports
  have arity := BoundMetadata.no_formals a.original (fun item member => (a.rows item member).2)
  have first : 0 < a.original.workers.length := List.length_pos_iff.mpr a.present
  have resolved := a.resolved ⟨0, first⟩
  have routines := Tool.all_protected a.original
  have count : 1 ≤ a.original.completed.info.routines.length := by
    rw [routines]
    exact Nat.le_trans resolved.positive resolved.bound
  have size : a.original.completed.info.routines.length ≤ a.original.workers.length := by
    rw [routines]
    exact capacity a.called
  have main := Tool.main_empty a.original
  exact ⟨a.final, a.main, congrArg List.length exports, arity, a.original.body.prefix_shape.1.symm,
    (BoundMetadata.declared a.original).1, routines, count, size, main.2.2, main.2.1,
    a.bound_worker, covered a⟩

end Inventory
end Silver.Packages.ProtectedObjects.StaticTasks
