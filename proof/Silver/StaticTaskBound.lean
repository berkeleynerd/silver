module

public import Silver.StaticTaskBoundInventory
public import Silver.StaticTaskBoundContext
public import Silver.StaticTaskAccepted
public import Silver.ProtectedToolRoute

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open PackageBindings Reader
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools.Protected.Driver

namespace TaskReports

/-- Active entries of the two package views. The native loops append
matching signatures in order and copy the same physical formal pool. -/
def functionView (item : Routine) : FunctionBindings.Signature :=
  ⟨item.specName.first, item.specName.after, item.formalFirst, item.count, item.resultKind, item.resultBounds⟩

def procedureView (item : Routine) : ProcedureBindings.Signature :=
  ⟨item.specName.first, item.specName.after, item.formalFirst, item.count, item.effectSummary⟩

def functionParameters (info : Metadata) : List FunctionBindings.Formal :=
  info.parameters.map fun p => ⟨p.specName.first, p.specName.after, p.kind, p.bounds, 0⟩

def procedureParameters (info : Metadata) : List ProcedureBindings.Formal :=
  info.parameters.map fun p => ⟨p.specName.first, p.specName.after, p.kind, p.bounds, p.mode, 0⟩

def functionLoop (acc : FunctionBindings.Metadata) (rows : List Routine) : FunctionBindings.Metadata :=
  rows.foldl (fun seen item =>
    if item.kind = .function then FunctionBindings.append seen (functionView item) else seen) acc

def procedureLoop (acc : ProcedureBindings.Metadata) (rows : List Routine) : ProcedureBindings.Metadata :=
  rows.foldl (fun seen item =>
    if item.kind = .procedure then ProcedureBindings.append seen (procedureView item) else seen) acc

def ownedFunctions (info : Metadata) : FunctionBindings.Metadata :=
  functionLoop {parameters := functionParameters info} info.routines

def ownedProcedures (info : Metadata) : ProcedureBindings.Metadata :=
  procedureLoop {parameters := procedureParameters info} info.routines

/-- The append loops preserve both the initial formal pool and the order
of every selected row, even when procedure and function rows interleave. -/
theorem function_loop (acc : FunctionBindings.Metadata) (rows : List Routine) :
    functionLoop acc rows = {acc with items :=
      acc.items ++ (rows.filter (fun r => decide (r.kind = .function))).map functionView} := by
  unfold functionLoop
  induction rows generalizing acc with
  | nil => simp
  | cons row rows ih =>
    rw [List.foldl_cons, ih]
    by_cases kind : row.kind = .function
    · simp [kind, FunctionBindings.append]
    · simp [kind]

theorem procedure_loop (acc : ProcedureBindings.Metadata) (rows : List Routine) :
    procedureLoop acc rows = {acc with items :=
      acc.items ++ (rows.filter (fun r => decide (r.kind = .procedure))).map procedureView} := by
  unfold procedureLoop
  induction rows generalizing acc with
  | nil => simp
  | cons row rows ih =>
    rw [List.foldl_cons, ih]
    by_cases kind : row.kind = .procedure
    · simp [kind, ProcedureBindings.append]
    · simp [kind]

/-- The procedure count and names are observed at the matching owner.
Main supplies its own views even though both contexts share Info. -/
def owns (q : Gate.ReportInput) : Bool :=
  q.unit.analysis.accepted && decide (q.scope = .packageUnit)

def functions (q : Gate.ReportInput) : FunctionBindings.Metadata :=
  match q.scope with
  | .packageUnit => ownedFunctions q.unit.analysis.packageInfo
  | .main => Gate.Operand.functions.eval q.unit

def procedures (q : Gate.ReportInput) : ProcedureBindings.Metadata :=
  match q.scope with
  | .packageUnit => ownedProcedures q.unit.analysis.packageInfo
  | .main => Gate.Operand.procedures.eval q.unit

def loaded (q : Gate.ReportInput) : Bool :=
  match q.scope with
  | .packageUnit => q.unit.analysis.packageInfo.ioLoaded
  | .main => q.unit.analysis.mainIOLoaded

def direct (q : Gate.ReportInput) : Names.OperationSet :=
  match q.scope with
  | .packageUnit => q.unit.analysis.packageInfo.directUses
  | .main => Gate.Operand.directUses.eval q.unit

def ownerUses (q : Gate.ReportInput) : Names.OperationSet :=
  match q.scope with
  | .packageUnit => {}
  | .main => Gate.Operand.ownUses.eval q.unit

def source (q : Gate.ReportInput) : Text := ⟨1, q.unit.sources.pool.take q.unit.sources.used⟩

structure ValidWorker (text : Text) (info : Metadata) (w : Worker) : Prop where
  positive : 1 ≤ w.target
  bounded : w.target ≤ info.protectedRoutineCount
  declaration : inUnit w.declaration (info.units .packageSpecification) = true
  follows : info.protectedSpecEnd.after ≤ w.declaration.first
  completion : inUnit w.completion (info.units .packageBody) = true
  opened : w.completion.after ≤ w.objectName.first
  object : w.objectName.after ≤ w.operationName.first
  call : w.operationName.after ≤ w.closing.first
  closing : inUnit w.closing (info.units .packageBody) = true
  bodyName : sameName text w.declaration w.completion = true
  endName : sameName text w.declaration w.closing = true
  singleton : sameName text w.objectName info.protectedObject = true
  operation : sameName text w.operationName (info.routineAt w.target).specName = true

structure ValidRoutine (info : Metadata) (ws : List Worker) (packageOwner : Bool)
    (views : ProcedureBindings.Metadata) (id : Nat) : Prop where
  procedure : (info.routineAt id).kind = .procedure
  unlocked : (info.routineAt id).acquiresProtected = false
  quiet : (info.routineAt id).effectSummary.transitiveUses.mayOutput = false
  isolated : (info.routineAt id).directCallees = emptyRoutineSet
  targeted : ∃ w ∈ ws, w.target = id
  owned : packageOwner = true →
    let row := ProcedureBindings.signature views id
    row.first = (info.routineAt id).specName.first ∧ row.after = (info.routineAt id).specName.after ∧
      row.count = 0 ∧ row.effects.directUses = {}

/-- The nonempty arm of Silver_Static_Task_Reports.Valid. Pattern
matching on [u,v] is the count-two implication on the active prefix. -/
structure Active (q : Gate.ReportInput) : Prop where
  enabled : q.unit.analysis.accepted = true
  owner : q.unit.analysis.packageInfo.protectedObject ≠ {}
  positive : 1 ≤ q.unit.analysis.packageInfo.protectedRoutineCount
  bounded : q.unit.analysis.packageInfo.protectedRoutineCount ≤ q.workers.length
  routines : q.unit.analysis.packageInfo.protectedRoutineCount = q.unit.analysis.packageInfo.routines.length
  states : q.unit.analysis.packageInfo.protectedStateCount = q.unit.analysis.packageInfo.states.length
  unlocked : q.unit.analysis.packageInfo.mainAcquiresProtected = false
  callees : q.unit.analysis.packageInfo.mainDirectCallees = emptyRoutineSet
  ceiling : q.ceiling = some false
  io : loaded q = false
  unitUses : direct q = {}
  ownUses : ownerUses q = {}
  functionCount : (functions q).items.length = 0
  functionParameters : (functions q).parameters.length = 0
  procedureParameters : (procedures q).parameters.length = 0
  procedureCount : (procedures q).items.length =
    if owns q then q.unit.analysis.packageInfo.routines.length else 0
  workers : ∀ w ∈ q.workers, ValidWorker (source q) q.unit.analysis.packageInfo w
  pair : ∀ u v, q.workers = [u,v] →
    u.declaration.after ≤ v.declaration.first ∧ u.closing.after ≤ v.completion.first ∧
      sameName (source q) u.declaration v.declaration = false
  rows : ∀ id, 1 ≤ id → id ≤ q.unit.analysis.packageInfo.routines.length →
    ValidRoutine q.unit.analysis.packageInfo q.workers (owns q) (procedures q) id

end TaskReports

def ValidReport (q : Gate.ReportInput) : Prop := q.workers.length = 0 ∨ TaskReports.Active q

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

private theorem no_io {bounded : sources.Representable} (admitted : inspect ctx sources bounded = some a) :
    a.original.finalInfo.ioLoaded = false := by
  have empty := BodyContext.empty (Nat.ne_of_gt (sources.span_bounds a.original.valid .packageBody).1)
    (BodyContext.guard admitted)
  have entry := BoundMetadata.loaded a.original
  dsimp only at entry
  rw [WorkerSpans.spec_units, empty] at entry
  exact entry

/-- These are the actual arguments of Read_Package_Proof. The absence of
an I/O context comes from a successful Inspect_Tasks control path. -/
theorem package_valid (host : Host) {bounded : sources.Representable}
    (admitted : inspect ctx sources bounded = some a) :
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
    b.routines.symm, b.states.symm, b.unlocked, b.callees, rfl, a.no_io admitted, BoundMetadata.uses a.original,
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
