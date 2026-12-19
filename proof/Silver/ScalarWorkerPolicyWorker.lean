module

public import Silver.ScalarWorkerPolicyViews
public import Silver.ScalarWorkerBound

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Inventory
open PackageBindings ApplicationUnits ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools.Protected.Driver

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

def reportWorkers := a.original.workers.map (·.toWorker)

theorem report_pair : a.reportWorkers = [a.reportSource.first, a.reportSource.second] := by
  rw [reportWorkers, a.original_pair]
  rfl

/-- Rows are selected in declaration order. The predicate table uses
exactly the ordered call inventory of the selected worker. -/
theorem report_calls (first : Bool) :
    Report.targets true a.reportSource.workerFirst (Report.task first) =
      (a.calls (if first then 0 else 1)).map Policy.Owner.action := by
  have selected := Report.role_order a.reportSource a.report_shape first
  rw [a.tasks, a.index] at selected
  unfold calls
  rw [selected]
  cases first <;> cases a.reportSource.workerFirst <;> rfl

theorem report_edges (first : Bool) (id : Nat) :
    Report.directTarget a.reportSource true (Report.task first) (.action id) = true ↔
      a.Reaches (.worker (if first then 0 else 1)) id := by
  rw [Report.direct_iff _ a.report_shape, a.report_calls, a.direct]
  simp

private theorem joined (first : Bool) :
    let w := a.raw first
    w.completion.after ≤ w.objectName.first ∧ w.objectName.after ≤ w.operationName.first ∧
    w.operationName.after ≤ w.closing.first := by
  let w := a.raw first
  have sequence := a.chronology first
  have before (x y : NameSpan) (h : [x,y].Sublist w.names) : x.after ≤ y.first :=
    (List.pairwise_cons.mp (sequence.sublist h)).1 _ (.head _)
  dsimp only
  refine ⟨before _ _ ?_, before _ _ ?_, before _ _ ?_⟩
  all_goals
    unfold ScalarReader.Worker.names
    split <;> simp only [ScalarReader.locals, ScalarReader.actuals, List.cons_append, List.nil_append]
    all_goals repeat' first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.nil_sublist _

private theorem valid_worker (first : Bool) :
    TaskReports.ValidWorker (metadataText (sources.pool.take sources.used))
      a.original.finalInfo (a.raw first).toWorker := by
  let w := a.raw first
  have member : w ∈ a.original.workers := a.original_member first
  have body := a.body_origin w member
  have close : w.closing ∈ w.names := by
    unfold ScalarReader.Worker.names
    simp
  have bindings := a.packed_bound w member
  have bounds : 1 ≤ w.target ∧ w.target ≤ a.original.finalInfo.protectedRoutineCount := by
    have count : a.original.finalInfo.protectedRoutineCount = 3 := (roles a).2.protectedCount
    rw [count]
    rcases bindings.role with h | h <;> omega
  obtain ⟨opened, called, closed⟩ := a.joined first
  refine ⟨bounds.1, bounds.2, ?_, a.after_protected w member, ?_, opened, called, closed,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [a.layout]
    exact (a.declaration_origin w member).1
  · rw [a.layout]
    exact (body _ (.head _)).1
  · rw [a.layout]
    exact (body _ close).1
  · rw [WorkerSpans.same_flip]
    exact bindings.opened
  · rw [WorkerSpans.same_flip]
    exact bindings.closed
  · exact bindings.owner
  · exact bindings.operation

theorem valid_workers :
    ∀ w ∈ a.reportWorkers, TaskReports.ValidWorker (metadataText (sources.pool.take sources.used))
      a.original.finalInfo w := by
  intro w member
  rw [a.report_pair, List.mem_cons, List.mem_singleton] at member
  rcases member with rfl | rfl
  · exact a.valid_worker true
  · exact a.valid_worker false

theorem report_sequence :
    let u := a.reportSource.first
    let v := a.reportSource.second
    u.declaration.after ≤ v.declaration.first ∧ u.closing.after ≤ v.completion.first ∧
      sameName (metadataText (sources.pool.take sources.used)) u.declaration v.declaration = false := by
  have declarations := a.packed.2.1
  rw [a.declared] at declarations
  have sequence := a.packed.2.2.1
  rw [a.original_pair] at sequence
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.pairwise_append] at sequence
  exact ⟨(List.pairwise_cons.mp declarations).1 _ (.head _),
    sequence.2.2 (a.raw true).closing (by simp [ScalarReader.Worker.names]) _ (.head _), a.disjoint⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission.Inventory
