module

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

end Silver.Packages.ProtectedObjects.StaticTasks
