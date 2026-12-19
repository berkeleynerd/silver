module

public import Silver.ScalarWorkerPolicyEffects
public import Silver.StaticTaskReportViews
public import Silver.StaticTaskBoundWorker
public import Silver.ScalarWorkerBoundFormals

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers
open PackageBindings ApplicationUnits ApplicationPackageNames StaticTasks
open ScalarFunctions.Initializers.MainPhysical.Application
open CurrentTools.Protected.Driver

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace Report

structure Signatures (info : Metadata) : Prop where
  empty : info.exports = []
  states : info.states.length = info.protectedStateCount
  actions : info.protectedRoutineCount = 3
  count : info.routines.length = 4
  pool : info.parameters.length = 3
  procedure : ∀ i, 1 ≤ i → i ≤ 3 → (info.routineAt i).kind = .procedure
  first : ∀ i, 1 ≤ i → i ≤ 3 → (info.routineAt i).formalFirst = i - 1
  counts : ∀ i, 1 ≤ i → i ≤ 3 → (info.routineAt i).count = if i = 1 then 0 else 1
  parameters : ∀ i, 1 ≤ i → i ≤ 3 →
    let p := info.parameterAt i
    p.mode = (if i = 1 then .output else .input) ∧ p.kind = .integer ∧ p.bounds = .full
  fn : (info.routineAt 4).kind = .function
  helper : (info.routineAt 4).formalFirst = 3 ∧ (info.routineAt 4).count = 1 ∧
    (info.routineAt 4).resultKind = .integer ∧ (info.routineAt 4).resultBounds = .full

open TaskReports
variable {info : Metadata}

private theorem expanded (n : info.routines.length = 4) :
    info.routines = [info.routineAt 1,info.routineAt 2,info.routineAt 3,info.routineAt 4] := by
  have each (i : Nat) (h : i < info.routines.length) :
      info.routineAt (i + 1) = info.routines[i] := by
    simp only [Metadata.routineAt, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem h, Option.getD_some]
  exact (List.eq_getElem_of_length_eq_four info.routines n).trans (by
    rw [each 0 (by omega), each 1 (by omega), each 2 (by omega), each 3 (by omega)])

theorem Signatures.views (ok : Signatures info) :
    (ownedFunctions info).items = [functionView (info.routineAt 4)] ∧
    (ownedProcedures info).items =
      [procedureView (info.routineAt 1),procedureView (info.routineAt 2),procedureView (info.routineAt 3)] ∧
    (ownedFunctions info).parameters = functionParameters info ∧
    (ownedProcedures info).parameters = procedureParameters info := by
  rw [ownedFunctions, function_loop, ownedProcedures, procedure_loop]
  simp [expanded ok.count, ok.procedure 1 (by decide) (by decide),
    ok.procedure 2 (by decide) (by decide), ok.procedure 3 (by decide) (by decide), ok.fn]

theorem Signatures.procedure_view (ok : Signatures info) (i : Nat) (pos : 1 ≤ i) (bound : i ≤ 3) :
    ProcedureBindings.signature (ownedProcedures info) i = procedureView (info.routineAt i) := by
  rw [ProcedureBindings.signature, ok.views.2.1]
  rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl <;> rfl

theorem Signatures.formal_view (ok : Signatures info) (i : Nat) (pos : 1 ≤ i) (bound : i ≤ 3) :
    let p := info.parameterAt i
    ProcedureBindings.parameter (ownedProcedures info) i =
      ⟨p.specName.first, p.specName.after, p.kind, p.bounds, p.mode, 0⟩ ∧
    FunctionBindings.parameter (ownedFunctions info) i =
      ⟨p.specName.first, p.specName.after, p.kind, p.bounds, 0⟩ := by
  have inside : i - 1 < info.parameters.length := by rw [ok.pool]; omega
  simp only [FunctionBindings.parameter, ProcedureBindings.parameter, ok.views.2.2.1,
    ok.views.2.2.2, procedureParameters, functionParameters, Metadata.parameterAt,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside,
    Option.map_some, Option.getD_some, and_self]

end Report

namespace Admission.Inventory

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

theorem report_signatures : Report.Signatures a.original.finalInfo := by
  have checked := a.signatures
  simp only [Admission.signatures, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    List.all_cons, List.all_nil, and_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨empty, states⟩, actions⟩, n⟩, pool⟩, zero⟩, f, g, h⟩, kind⟩, output⟩, _⟩, result⟩ := checked
  simp only [slot, Bool.and_eq_true, decide_eq_true_eq] at f g h
  obtain ⟨⟨⟨⟨⟨⟨⟨feed, _⟩, first⟩, one⟩, mode⟩, arg⟩, _⟩, full⟩ := f
  obtain ⟨⟨⟨⟨⟨⟨⟨take, _⟩, second⟩, single⟩, input⟩, param⟩, _⟩, domain⟩ := g
  obtain ⟨⟨⟨⟨⟨⟨⟨publish, _⟩, third⟩, count⟩, inMode⟩, ty⟩, _⟩, bounds⟩ := h
  have noPool : (a.original.finalInfo.routineAt 1).formalFirst = 0 := by
    have row := a.routine_valid 1 (by decide) (by decide)
    simp only [routineValid, Bool.and_eq_true, zero, ↓reduceIte] at row
    exact of_decide_eq_true row.1.1.1.1.1.1.2
  refine ⟨empty, states, actions, n, pool, ?_, ?_, ?_, ?_, kind, third, count, output, result⟩
  all_goals
    intro i pos bound
    rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl
  · exact feed
  · exact take
  · exact publish
  · exact noPool
  · exact first
  · exact second
  · exact zero
  · exact one
  · exact single
  · exact ⟨mode, arg, full⟩
  · exact ⟨input, param, domain⟩
  · exact ⟨inMode, ty, bounds⟩

theorem summary (i : Nat) (pos : 1 ≤ i) (bound : i ≤ 4) :
    let row := a.original.finalInfo.routineAt i
    row.acquiresProtected = false ∧ row.effectSummary = {} ∧ row.directCallees = emptyRoutineSet := by
  by_cases action : i ≤ 3
  · have valid := a.routine_valid i pos bound
    have active : i ≤ a.original.finalInfo.protectedRoutineCount := by
      rw [a.report_signatures.actions]
      exact action
    simp only [routineValid, Bool.and_eq_true] at valid
    obtain ⟨⟨⟨⟨⟨_, protectedRow⟩, _⟩, _⟩, _⟩, _⟩ := valid
    simp only [active, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at protectedRow
    exact ⟨protectedRow.1.2, a.prefix.action_summary i pos action, protectedRow.1.1.2⟩
  · have last : i = 4 := by omega
    subst i
    have checked := a.original.checked
    simp only [actions, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨_, calls⟩, lock⟩, effects⟩, _⟩, _⟩, _⟩ := checked
    exact ⟨lock, effects, calls⟩

theorem report_context :
    a.original.finalInfo.directUses = {} ∧ a.original.finalInfo.ioLoaded = false ∧
    a.original.finalInfo.protectedObject ≠ {} ∧ 0 < a.original.finalInfo.states.length := by
  apply a.prefix.context
  change (a.original.completed.info.routineAt a.original.completed.info.completed).kind = .function
  rw [(roles a).2.completed]
  exact a.report_signatures.fn

end Admission.Inventory

namespace Report
/-- Has_Explicit_Output ranges over the routine's active slice, including
the count and starting-index guards on the native formal pool. -/
def explicit (info : Metadata) (i : Nat) : Bool :=
  let r := info.routineAt i
  decide (r.kind = .procedure ∧ 0 < r.count ∧ 0 < r.formalFirst ∧
    r.formalFirst ≤ info.parameters.length ∧ r.count ≤ info.parameters.length - r.formalFirst + 1) &&
    (List.range r.count).any fun offset =>
      let p := info.parameterAt (r.formalFirst + offset)
      decide (p.mode = .output ∨ p.mode = .inputOutput)

theorem Signatures.output {info} (ok : Signatures info) (i : Nat) (pos : 1 ≤ i) (bound : i ≤ 3) :
    explicit info i = decide (i = 2) := by
  simp only [explicit, ok.procedure i pos bound, ok.counts i pos bound, ok.first i pos bound, ok.pool]
  have out : (info.parameterAt 1).mode = .output := (ok.parameters 1 (by decide) (by decide)).1
  have input : (info.parameterAt 2).mode = .input := (ok.parameters 2 (by decide) (by decide)).1
  rcases show i = 1 ∨ i = 2 ∨ i = 3 by omega with rfl | rfl | rfl
  · rfl
  · change (decide ((info.parameterAt 1).mode = .output ∨
      (info.parameterAt 1).mode = .inputOutput) || false) = true
    rw [out]; rfl
  · change (decide ((info.parameterAt 2).mode = .output ∨
      (info.parameterAt 2).mode = .inputOutput) || false) = false
    rw [input]; rfl

structure ViewRow (text : Text) (info : Metadata) (w : Reader.Worker)
    (functions : FunctionBindings.Metadata) (procedures : ProcedureBindings.Metadata)
    (i : Nat) : Prop where
  procedure :
    let row := ProcedureBindings.signature procedures i
    let action := info.routineAt i
    row.first = action.specName.first ∧ row.after = action.specName.after ∧
      row.count = (if i = 1 then 0 else 1) ∧ row.formalFirst = i-1 ∧ row.effects.directUses = {}
  pool :
    let p := ProcedureBindings.parameter procedures i
    let f := FunctionBindings.parameter functions i
    p.mode = (if i = 1 then .output else .input) ∧ p.kind = .integer ∧
      p.bounds = .full ∧ p.typeId = 0 ∧ p.first = f.first ∧ p.after = f.after ∧
      f.kind = .integer ∧ f.bounds = .full ∧ f.typeId = 0
  location :
    let p := ProcedureBindings.parameter procedures i
    (info.routineAt (i+1)).specName.after ≤ p.first ∧
      validName text ⟨p.first,p.after⟩ = true ∧
      p.after ≤ (if i = 1 then (info.routineAt 3).specName.first
        else if i = 2 then info.protectedSpecEnd.first else w.declaration.first)

def Views (text : Text) (info : Metadata) (w : Reader.Worker) (owns : Bool)
    (functions : FunctionBindings.Metadata) (procedures : ProcedureBindings.Metadata) : Prop :=
  if !owns then
    functions.items.length = 0 ∧ functions.parameters.length = 0 ∧
      procedures.items.length = 0 ∧ procedures.parameters.length = 0
  else
    let fn := FunctionBindings.signature functions 1
    functions.items.length = 1 ∧ functions.parameters.length = 3 ∧
      procedures.items.length = 3 ∧ procedures.parameters.length = 3 ∧
      fn.first = (info.routineAt 4).specName.first ∧ fn.after = (info.routineAt 4).specName.after ∧
      fn.count = 1 ∧ fn.formalFirst = 3 ∧ fn.resultKind = .integer ∧ fn.resultBounds = .full ∧
      ∀ i, 1 ≤ i → i ≤ 3 → ViewRow text info w functions procedures i

end Report
namespace Admission.Inventory
open TaskReports

variable {ctx : CurrentTools.Context} {sources : Bundle} (a : Inventory ctx sources)

theorem report_views :
    Report.Views (metadataText (sources.pool.take sources.used)) a.original.finalInfo
      a.reportSource.first true (ownedFunctions a.original.finalInfo)
      (ownedProcedures a.original.finalInfo) := by
  have sig := a.report_signatures
  obtain ⟨fn, call, fparams, pparams⟩ := sig.views
  have helper : FunctionBindings.signature (ownedFunctions a.original.finalInfo) 1 =
      functionView (a.original.finalInfo.routineAt 4) := by
    rw [FunctionBindings.signature, fn]
    rfl
  simp only [Report.Views, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    fn, call, fparams, pparams, procedureParameters, functionParameters, List.length_map,
    List.length_cons, List.length_nil, sig.pool, helper, functionView,
    sig.helper.1, sig.helper.2.1, sig.helper.2.2.1, sig.helper.2.2.2,
    true_and]
  intro i pos bound
  obtain ⟨procedure, function⟩ := sig.formal_view i pos bound
  obtain ⟨mode, kind, bounds⟩ := sig.parameters i pos bound
  have summary := (a.summary i pos (by omega)).2.1
  constructor
  · rw [sig.procedure_view i pos bound]
    exact ⟨rfl, rfl, sig.counts i pos bound, sig.first i pos bound,
      congrArg ProcedureBindings.EffectSummary.directUses summary⟩
  · rw [procedure, function]
    exact ⟨mode, kind, bounds, rfl, rfl, rfl, kind, bounds, rfl⟩
  · rw [procedure]
    exact a.formal_bounds _ (a.original_member true) i pos bound

end Admission.Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers
