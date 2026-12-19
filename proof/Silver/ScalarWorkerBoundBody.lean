module

public import Silver.ScalarWorkerBoundSignatures

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission

open Compose PackageBindings ApplicationUnits ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem completed_position {text frame info expression calls result}
    (accepted : Completion.run expression calls text frame info = result)
    (live : result.globals.position ≠ 0) :
    frame.position < result.globals.position ∧
      (result.info.routineAt result.info.completed).bodyAfter = result.globals.position := by
  subst result
  obtain ⟨room, _, _, _, result, parsed, installed⟩ := Completion.accepted_arm live
  obtain ⟨_, _, _, stored⟩ := result.stored (text := text) (globals := frame) room
  rw [installed, stored]
  exact ⟨(Completion.arm_progress parsed).1, rfl⟩

namespace Inventory

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

/-- The reader starts immediately after the ordinary function. Both the
protected completion and the function advanced in the original body. -/
theorem body_start :
    (sources.units .packageBody).first ≤ a.original.completed.globals.position := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, advanced, cursor⟩ := a.prefix.body.source
  have initial := Nat.lt_trans a.prefix.positions.2.1 advanced
  have read : (sources.units .packageBody).first < a.prefix.protectedBody.globals.position := by
    rw [cursor]
    exact initial
  exact Nat.le_of_lt (Nat.lt_trans read (completed_position a.original.ordinary a.original.done).1)

theorem helper_end :
    (a.original.finalInfo.routineAt 4).bodyAfter = a.original.completed.globals.position := by
  have endAt := (completed_position a.original.ordinary a.original.done).2
  rw [(roles a).2.completed] at endAt
  exact endAt

theorem worker_declaration (w : ScalarReader.Worker) (member : w ∈ a.original.workers) :
    w.declaration ∈ a.original.toStart.names := by
  rw [← (roles a).2.names]
  exact List.mem_map.mpr ⟨w,member,rfl⟩

theorem declaration_origin (w : ScalarReader.Worker) (member : w ∈ a.original.workers) :
    inUnit w.declaration (sources.units .packageSpecification) = true ∧
    a.original.toStart.signature.header.position ≤ w.declaration.first := by
  have name := a.worker_declaration w member
  exact ⟨ScalarReader.declarations_in_spec a.original.valid a.original.declarations _ name,
    ((ScalarReader.declarations_order a.original.declarations).between _ name).1⟩

theorem body_origin (w : ScalarReader.Worker) (member : w ∈ a.original.workers) :
    ∀ s ∈ w.names, inUnit s (sources.units .packageBody) = true ∧
      a.original.completed.globals.position ≤ s.first := by
  intro s site
  have all := List.mem_flatMap.mpr ⟨w, member, site⟩
  obtain ⟨_, order, _⟩ := (roles a).2.order
  exact ⟨(roles a).2.in_body a.original.valid a.body_start s all, (order.between s all).1⟩

theorem worker_after_helper (w : ScalarReader.Worker) (member : w ∈ a.original.workers) :
    (a.original.finalInfo.routineAt 4).bodyAfter ≤ w.completion.first := by
  rw [a.helper_end]
  exact (a.body_origin w member _ (.head _)).2

theorem declaration_footer :
    ∃ p, Reader.footer (sources.prefix .packageSpecification) p
      (ScalarReader.unitName a.original.toStart.signature.info) = true := by
  have present := a.original.declarations
  unfold Start.names ScalarReader.declarations ScalarReader.Grammar.declarations at present
  dsimp only at present
  obtain ⟨_, closed, _⟩ := ScalarReader.choose_shape present
  exact ⟨_,closed⟩

theorem body_footer :
    ∃ p, ScalarReader.Ordered a.original.completed.globals.position
      (a.original.workers.flatMap ScalarReader.Worker.names) p ∧
        Reader.footer (sources.prefix .packageBody) p (ScalarReader.unitName a.original.finalInfo) = true :=
  (roles a).2.order

theorem null_main :
    InspectNative.NullMain (sources.pool.take sources.used) (sources.units .mainBody).first
      (ScalarReader.unitName a.original.finalInfo) a.original.finalInfo.mainName := by
  apply InspectNative.main_source (name := a.original.finalInfo.mainName) rfl
  intro absent
  have name := a.main
  simp only [hasMainDeclaration, absent, Bool.and_eq_true] at name
  have live := (of_decide_eq_true (Bool.and_eq_true_iff.mp name.1.1).1).2.2.2.1
  exact Nat.lt_irrefl 0 live

theorem main_site :
    validName (metadataText (sources.pool.take sources.used)) a.original.finalInfo.mainName = true ∧
    inUnit a.original.finalInfo.mainName (sources.units .mainBody) = true := by
  have name := a.main
  simp only [hasMainDeclaration, Bool.and_eq_true, a.layout] at name
  exact name.1

end Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
