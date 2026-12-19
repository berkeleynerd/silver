module

public import Silver.StaticTaskBoundInventory
public import Silver.StaticTaskBoundContext
public import Silver.StaticTaskAccepted
public import Silver.StaticTaskReportViews

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open PackageBindings Reader
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools.Protected.Driver

namespace Inventory
open TaskReports

variable {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
  (a : Inventory ctx sources)

private theorem report_worker (w : Worker) (member : w ∈ a.original.workers) :
    ValidWorker ⟨1, sources.pool.take sources.used⟩ a.original.finalInfo w := by
  have checked := a.bound_worker w member
  obtain ⟨first, opened, called, closed⟩ := WorkerSpans.order a w member
  refine ⟨checked.positive, checked.bound, checked.declaration,
    Nat.le_trans (BoundMetadata.cursor a.original) first, checked.completion, opened, called, closed,
    checked.closing, ?_, ?_, checked.owner, checked.operation⟩
  · rw [WorkerSpans.same_flip]
    exact checked.opened
  · rw [WorkerSpans.same_flip]
    exact checked.closed

private theorem functions_empty : (ownedFunctions a.original.finalInfo).items = [] := by
  have empty : a.original.finalInfo.routines.filter (fun r => decide (r.kind = .function)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r member
    simp [(a.rows r member).1]
  rw [ownedFunctions, function_loop]
  have selected := congrArg (List.map functionView) empty
  exact selected

private theorem procedure_rows :
    (ownedProcedures a.original.finalInfo).items = a.original.finalInfo.routines.map procedureView := by
  have all : a.original.finalInfo.routines.filter (fun r => decide (r.kind = .procedure)) =
      a.original.finalInfo.routines :=
    List.filter_eq_self.mpr (fun item member => decide_eq_true (a.rows item member).1)
  rw [ownedProcedures, procedure_loop]
  have selected := congrArg (List.map procedureView) all
  exact selected

private theorem at_procedure (id : Nat) (positive : 1 ≤ id)
    (bounded : id ≤ a.original.finalInfo.routines.length) :
    ProcedureBindings.signature (ownedProcedures a.original.finalInfo) id =
      procedureView (a.original.finalInfo.routineAt id) := by
  have active : id - 1 < a.original.finalInfo.routines.length := by omega
  simp only [ProcedureBindings.signature, a.procedure_rows, Metadata.routineAt,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem active,
    Option.map_some, Option.getD_some]

private theorem routine (packageOwner : Bool) (views : ProcedureBindings.Metadata)
    (selected : packageOwner = true → views = ownedProcedures a.original.finalInfo)
    (id : Nat) (positive : 1 ≤ id) (bounded : id ≤ a.original.finalInfo.routines.length) :
    ValidRoutine a.original.finalInfo a.original.workers packageOwner views id := by
  have checked := a.bound
  obtain ⟨kind, zero, called⟩ := checked.covered id positive bounded
  have active : id ≤ a.original.finalInfo.protectedRoutineCount := by
    rw [← checked.routines]
    exact bounded
  obtain ⟨empty, unlocked⟩ := Tool.isolated a.original positive active
  have summary : (a.original.finalInfo.routineAt id).effectSummary = {} :=
    BoundMetadata.effects a.original positive bounded kind
  refine ⟨kind, unlocked, ?_, empty, called, ?_⟩
  · rw [summary]
    rfl
  · intro owned
    dsimp only
    rw [selected owned, a.at_procedure id positive bounded]
    exact ⟨rfl, rfl, zero, congrArg ProcedureBindings.EffectSummary.directUses summary⟩

private theorem routine_count : 1 ≤ a.original.finalInfo.protectedRoutineCount ∧
    a.original.finalInfo.protectedRoutineCount ≤ a.original.workers.length := by
  rw [← a.bound.routines]
  exact ⟨a.bound.positive, a.bound.bounded⟩

private theorem no_io : a.original.finalInfo.ioLoaded = false :=
  BoundMetadata.loaded a.original

/-- These are the actual arguments of Read_Package_Proof. The absence of
an I/O context comes from a successful Inspect_Tasks control path. -/
theorem package_valid (host : Host) {bounded : sources.Representable}
    (_admitted : inspect ctx sources bounded = some a) :
    ValidReport (Gate.packageInput (a.reading.job host) a.original.workers) := by
  rw [Gate.package_input]
  have b := a.bound
  have noFunctions : (ownedFunctions a.original.finalInfo).items.length = 0 :=
    congrArg List.length a.functions_empty
  have noFunctionParameters : (ownedFunctions a.original.finalInfo).parameters.length = 0 := by
    rw [ownedFunctions, function_loop]
    simpa only [functionParameters, List.length_map] using b.parameters
  have noProcedureParameters : (ownedProcedures a.original.finalInfo).parameters.length = 0 := by
    rw [ownedProcedures, procedure_loop]
    simpa only [procedureParameters, List.length_map] using b.parameters
  have count : (ownedProcedures a.original.finalInfo).items.length = a.original.finalInfo.routines.length :=
    (congrArg List.length a.procedure_rows).trans (List.length_map procedureView)
  exact .inr ⟨rfl, (BoundMetadata.declared a.original).2, a.routine_count.1, a.routine_count.2,
    b.routines.symm, b.states.symm, b.unlocked, b.callees, rfl, a.no_io, BoundMetadata.uses a.original,
    rfl, noFunctions, noFunctionParameters, noProcedureParameters, count, a.report_worker,
    WorkerSpans.pair a, a.routine true (ownedProcedures a.original.finalInfo) (fun _ => rfl)⟩

/-- Main receives Not_Required after the independent worker assessment.
Its local function and procedure lists and both usage masks are empty. -/
theorem main_valid (host : Host) :
    ValidReport (Gate.mainInput (a.reading.job host) a.original.workers (some false)) := by
  rw [Gate.main_input]
  have b := a.bound
  exact .inr ⟨rfl, (BoundMetadata.declared a.original).2, a.routine_count.1, a.routine_count.2,
    b.routines.symm, b.states.symm, b.unlocked, b.callees, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    a.report_worker, WorkerSpans.pair a, a.routine false {} (by intro denied; contradiction)⟩

end Inventory
end Silver.Packages.ProtectedObjects.StaticTasks
