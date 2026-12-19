module

public import Silver.StaticTaskBoundSyntax
public import Silver.StaticTaskBoundInventory
public import Silver.StaticTaskReportViews

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.Bounds
open PackageBindings Reader
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected.Driver

set_option maxRecDepth 4096

/-- Pure short-circuit conjunction. Each quantified worker is checked
with the worker expression from the same rendered program. -/
def every {α : Type} (test : α → Prop) : List α → Prop
  | [] => True
  | check :: rest => test check ∧ every test rest

def Field.read (w : Worker) : Field → NameSpan
  | .graph name => name.span w
  | .completion => w.completion
  | .closing => w.closing
  | .objectName => w.objectName

def Site.read (info : Metadata) (w : Worker) : Site → NameSpan
  | .localName field => field.read w
  | .specEnd => info.protectedSpecEnd
  | .singleton => info.protectedObject
  | .selected => (info.routineAt w.target).specName

def Guard.run (text : Text) (info : Metadata) (w : Worker) : Guard → Prop
  | .inUnit site part => PackageBindings.inUnit (site.read info w) (info.units part) = true
  | .same left right => sameName text (left.read info w) (right.read info w) = true
  | .follows later earlier => (earlier.read info w).after ≤ (later.read info w).first
  | .precedes earlier later => (earlier.read info w).after ≤ (later.read info w).first
  | .target => 1 ≤ w.target ∧ w.target ≤ info.protectedRoutineCount

def Count.read (info : Metadata) (ws : List Worker) : Count → Nat
  | .workers => ws.length
  | .states => info.states.length
  | .protectedStates => info.protectedStateCount
  | .routines => info.routines.length
  | .protectedRoutines => info.protectedRoutineCount

def Size.run (info : Metadata) (ws : List Worker) : Size → Prop
  | .equal lhs rhs => lhs.read info ws = rhs.read info ws
  | .nonempty field => 0 < field.read info ws
  | .within field upper => 1 ≤ field.read info ws ∧ field.read info ws ≤ upper.read info ws

def Bound.run (checks : List Guard) (text : Text) (info : Metadata) (ws : List Worker) : Bound → Prop
  | .metadata => completeMetadata text info = true ∧ hasMainDeclaration text info = true
  | .empty => info.exports.length = 0 ∧ info.parameters.length = 0
  | .state balance nonempty => balance.run info ws ∧ nonempty.run info ws
  | .count test => test.run info ws
  | .main => info.mainAcquiresProtected = false ∧ info.mainDirectCallees = emptyRoutineSet
  | .workers => ∀ w ∈ ws, every (Guard.run text info w) checks
  | .covered => ∀ id, 1 ≤ id → id ≤ info.routines.length →
    (info.routineAt id).kind = .procedure ∧ (info.routineAt id).count = 0 ∧
      ∃ w ∈ ws, w.target = id

def Evidence.run (p : Evidence) (text : Text) (info : Metadata) (ws : List Worker) : Prop :=
  every (Bound.run p.worker text info ws) p.inventory

theorem bound_worker_iff (text : Text) (info : Metadata) (w : Worker) :
    every (Guard.run text info w) evidence.worker ↔ BoundWorker text info w := by
  constructor
  · rintro ⟨d, c, e, o, n, bodyName, endName, owner, ⟨lo, hi⟩, operation, _⟩
    exact ⟨d, c, e, o, n, bodyName, endName, owner, lo, hi, operation⟩
  · rintro ⟨d, c, e, o, n, bodyName, endName, owner, lo, hi, operation⟩
    exact ⟨d, c, e, o, n, bodyName, endName, owner, ⟨lo, hi⟩, operation, trivial⟩

theorem evidence_iff (text : Text) (info : Metadata) (ws : List Worker) :
    evidence.run text info ws ↔ BoundInventory text info ws := by
  constructor
  · rintro ⟨⟨complete, main⟩, ⟨exports, parameters⟩, ⟨states, nonempty⟩, routines, ⟨lo, hi⟩,
      ⟨unlocked, callees⟩, checked, covered, _⟩
    exact ⟨complete, main, exports, parameters, states, nonempty, routines, lo, hi, unlocked, callees,
      fun w member => (bound_worker_iff text info w).mp (checked w member), covered⟩
  · rintro ⟨complete, main, exports, parameters, states, nonempty, routines, lo, hi,
      unlocked, callees, checked, covered⟩
    exact ⟨⟨complete, main⟩, ⟨exports, parameters⟩, ⟨states, nonempty⟩, routines, ⟨lo, hi⟩,
      ⟨unlocked, callees⟩, fun w member => (bound_worker_iff text info w).mpr (checked w member),
      covered, trivial⟩

def Pair.run (text : Text) (u v : Worker) : Pair → Prop
  | .ordered first second => (first.read u).after ≤ (second.read v).first
  | .distinct first second => sameName text (first.read u) (second.read v) = false

def Signature.run (item : Routine) (view : ProcedureBindings.Signature) : Signature → Prop
  | .first => view.first = item.specName.first
  | .after => view.after = item.specName.after
  | .count => view.count = 0
  | .effects => view.effects.directUses = {}

def Row.run (q : Gate.ReportInput) (id : Nat) : Row → Prop
  | .procedure => (q.unit.analysis.packageInfo.routineAt id).kind = .procedure
  | .unlocked => (q.unit.analysis.packageInfo.routineAt id).acquiresProtected = false
  | .quiet => (q.unit.analysis.packageInfo.routineAt id).effectSummary.transitiveUses.mayOutput = false
  | .isolated => (q.unit.analysis.packageInfo.routineAt id).directCallees = emptyRoutineSet
  | .targeted => ∃ w ∈ q.workers, w.target = id
  | .owned checks => TaskReports.owns q = true →
    every (Signature.run (q.unit.analysis.packageInfo.routineAt id)
      (ProcedureBindings.signature (TaskReports.procedures q) id)) checks

def Valid.run (checks : List Guard) (q : Gate.ReportInput) : Valid → Prop
  | .enabled => q.unit.analysis.accepted = true ∧ q.unit.analysis.packageInfo.protectedObject ≠ {}
  | .count test => test.run q.unit.analysis.packageInfo q.workers
  | .unlocked => q.unit.analysis.packageInfo.mainAcquiresProtected = false
  | .callees => q.unit.analysis.packageInfo.mainDirectCallees = emptyRoutineSet
  | .ceiling => q.ceiling = some false
  | .io => TaskReports.loaded q = false
  | .unitUses => TaskReports.direct q = {}
  | .ownerUses => TaskReports.ownerUses q = {}
  | .functions => (TaskReports.functions q).items.length = 0 ∧
      (TaskReports.functions q).parameters.length = 0
  | .parameters => (TaskReports.procedures q).parameters.length = 0
  | .procedures => (TaskReports.procedures q).items.length =
    if TaskReports.owns q then q.unit.analysis.packageInfo.routines.length else 0
  | .workers => ∀ w ∈ q.workers, every (Guard.run (TaskReports.source q) q.unit.analysis.packageInfo w) checks
  | .pair tests => ∀ u v, q.workers = [u,v] → every (Pair.run (TaskReports.source q) u v) tests
  | .rows tests => ∀ id, 1 ≤ id → id ≤ q.unit.analysis.packageInfo.routines.length → every (Row.run q id) tests

def Report.run (p : Report) (q : Gate.ReportInput) : Prop :=
  p.bypass.read q.unit.analysis.packageInfo q.workers = 0 ∨ every (Valid.run p.worker q) p.active

theorem valid_worker_iff (text : Text) (info : Metadata) (w : Worker) :
    every (Guard.run text info w) report.worker ↔ TaskReports.ValidWorker text info w := by
  constructor
  · rintro ⟨⟨lo, hi⟩, d, follows, c, opened, obj, call, e, bodyName, endName, owner, op, _⟩
    exact ⟨lo, hi, d, follows, c, opened, obj, call, e, bodyName, endName, owner, op⟩
  · rintro ⟨lo, hi, d, follows, c, opened, obj, call, e, bodyName, endName, owner, op⟩
    exact ⟨⟨lo, hi⟩, d, follows, c, opened, obj, call, e, bodyName, endName, owner, op, trivial⟩

/-- Both directions hold for arbitrary report arguments, including the
zero-worker bypass. On the two-worker arm the quantified variables are
precisely the first and second active elements, in that order. -/
theorem report_iff (q : Gate.ReportInput) : report.run q ↔ ValidReport q := by
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨enabled, owner⟩, ⟨lo, hi⟩, routines, states, unlocked, callees, ceiling, io, unitUses,
      ownUses, ⟨functions, formals⟩, parameters, procedures, checked, pair, rows, _⟩
    refine ⟨enabled, owner, lo, hi, routines, states, unlocked, callees, ceiling, io, unitUses, ownUses,
      functions, formals, parameters, procedures, ?_, ?_, ?_⟩
    · exact fun w member => (valid_worker_iff _ _ w).mp (checked w member)
    · intro u v both
      obtain ⟨decl, bodyOrder, distinct, _⟩ := pair u v both
      exact ⟨decl, bodyOrder, distinct⟩
    · intro id positive bounded
      obtain ⟨kind, free, quiet, isolated, targeted, owned, _⟩ := rows id positive bounded
      refine ⟨kind, free, quiet, isolated, targeted, ?_⟩
      intro packageOwner
      obtain ⟨first, after, count, effects, _⟩ := owned packageOwner
      exact ⟨first, after, count, effects⟩
  · rintro ⟨enabled, owner, lo, hi, routines, states, unlocked, callees, ceiling, io, unitUses,
      ownUses, functions, formals, parameters, procedures, checked, pair, rows⟩
    refine ⟨⟨enabled, owner⟩, ⟨lo, hi⟩, routines, states, unlocked, callees, ceiling, io, unitUses,
      ownUses, ⟨functions, formals⟩, parameters, procedures, ?_, ?_, ?_, trivial⟩
    · exact fun w member => (valid_worker_iff _ _ w).mpr (checked w member)
    · intro u v both
      obtain ⟨decl, bodyOrder, distinct⟩ := pair u v both
      exact ⟨decl, bodyOrder, distinct, trivial⟩
    · intro id positive bounded
      obtain ⟨kind, free, quiet, isolated, targeted, owned⟩ := rows id positive bounded
      refine ⟨kind, free, quiet, isolated, targeted, ?_, trivial⟩
      intro packageOwner
      obtain ⟨first, after, count, effects⟩ := owned packageOwner
      exact ⟨first, after, count, effects, trivial⟩

end Silver.Packages.ProtectedObjects.StaticTasks.Bounds
