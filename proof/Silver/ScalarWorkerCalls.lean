module

public import Silver.ScalarWorkerProgram
public import Silver.StaticTaskToolDomain

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
open Compose PackageBindings ApplicationUnits ApplicationPackageNames ApplicationPackageDeclarations
open ApplicationPackageBodies ScalarFunctions.Initializers.MainPhysical.Application
open StaticTasks.Tool (mainFields initial_fields start_fields members_fields components_fields
  unit_fields completion_fields body_fields)

variable {ctx : CurrentTools.Context} {sources : Bundle}
set_option maxHeartbeats 4000000

theorem Prefix.main_empty (r : Prefix ctx sources) :
    r.completed.info.mainName = {} ∧ r.completed.info.mainDirectCallees = emptyRoutineSet ∧
      r.completed.info.mainAcquiresProtected = false := by
  obtain ⟨history⟩ := r.declaration
  obtain ⟨saved, inner, rows, ended, entry, readings, live, _, _, _, footer, _⟩ := r.body.source
  have same := (components_fields history.components).trans ((members_fields history.members).trans
    ((StaticTasks.Tool.start_fields history.entered).trans (initial_fields r.entered)))
  have body := body_fields readings live
  rw [entry.name] at body
  have sig := congrArg mainFields (readSignature_exec (sources.prefix .packageSpecification)
    r.spec.exports r.spec.info false).retains_fields
  change mainFields r.signature.info = mainFields r.spec.info at sig
  have success := r.done
  rw [← r.ordinary] at success
  have done : mainFields r.completed.info = mainFields {units := sources.units} := by
    rw [← r.ordinary, completion_fields success, footer]
    exact body.trans ((unit_fields r.started).trans (sig.trans same))
  exact ⟨congrArg Prod.fst done, congrArg (fun a => a.2.1) done, congrArg (fun a => a.2.2) done⟩

namespace Inventory
inductive Caller
  | main
  | routine (id : Nat)
  | worker (i : Fin 2)
variable (a : Inventory ctx sources)

def member (i : Fin 2) : StaticTasks.ScalarReader.Worker :=
  a.original.workers[i.val]'(by rw [(roles a).2.two]; exact i.isLt)

theorem belongs (i : Fin 2) : a.member i ∈ a.original.workers := List.getElem_mem _

theorem bound (i : Fin 2) :
    StaticTasks.ScalarReader.Bound (sources.prefix .packageBody) a.original.completed.info
      a.original.names (a.member i) := (roles a).2.bound _ (a.belongs i)

/-- The first protected target determines which declared worker
executes the private assignment, even for a consumer-first source. -/
def computingFirst : Bool := decide ((a.member 0).target = 2)

def table : a.prefix.Table := Classical.choice a.prefix.table

def helper : Prefix.Function a.table := Classical.choice a.table.function

def program : Program := a.helper.program a.computingFirst

theorem safety : Safety a.program := a.helper.safe _

theorem order :
    (a.member a.program.worker).target = 2 ∧ (a.member a.program.feeder).target = 1 := by
  have targets : (a.member 0).target = 1 ∧ (a.member 1).target = 2 ∨
      (a.member 0).target = 2 ∧ (a.member 1).target = 1 := by
    have atIndex (i : Fin 2) :
        (a.original.workers.map (·.target))[i.val]? = some (a.member i).target := by
      rw [List.getElem?_map, List.getElem?_eq_getElem (by rw [(roles a).2.two]; exact i.isLt)]
      rfl
    have first := atIndex 0
    have second := atIndex 1
    rcases (roles a).2.roles with left | right
    · rw [left] at first second
      exact .inl ⟨(Option.some.inj first).symm, (Option.some.inj second).symm⟩
    · rw [right] at first second
      exact .inr ⟨(Option.some.inj first).symm, (Option.some.inj second).symm⟩
  rcases targets with ⟨first, second⟩ | ⟨first, second⟩ <;>
    simp [program, Prefix.Function.program, Program.worker, Program.feeder, computingFirst, first, second]

theorem operands :
    StaticTasks.ScalarReader.BoundSites (sources.prefix .packageBody) a.original.completed.info
      a.original.names (a.member a.program.worker).scalar ∧
    (a.member a.program.feeder).scalar = {} := by
  constructor
  · exact ((a.bound _).role.resolve_left (by have := a.order.1; omega)).2
  · exact ((a.bound _).role.resolve_right (by have := a.order.2; omega)).2

def calls (i : Fin 2) : List Nat :=
  if (a.member i).target = 2 then [2,4,3] else [1]

theorem actual_calls :
    a.calls a.program.worker = [2,4,3] ∧ a.calls a.program.feeder = [1] := by
  simp [calls, a.order.1, a.order.2]

theorem no_nested (id next : Nat) :
    ¬Locking.Direct a.original.completed.info (.routine id) next := by
  intro edge
  have active := edge.2.1
  rw [(roles a).2.routineCount] at active
  by_cases action : id ≤ 3
  · have held : Locking.holds a.original.completed.info (.routine id) = true :=
      decide_eq_true ⟨edge.1, by rw [(roles a).2.protectedCount]; exact action⟩
    exact Locking.protected_cannot_call a.complete held edge
  have fourth : id = 4 := by omega
  subst id
  have checked := a.original.checked
  simp only [actions, Bool.and_eq_true, decide_eq_true_eq] at checked
  have called := edge.2.2
  have noCalls : (a.original.completed.info.routineAt 4).directCallees = emptyRoutineSet :=
    checked.1.1.1.1.1.2
  rw [noCalls] at called
  obtain ⟨_, limit, present⟩ := called
  have index : next - 1 < maxRoutines := by omega
  simp [index, RoutineSet.get, emptyRoutineSet, List.getD_eq_getElem?_getD] at present

/-- All possible source calls including paths through Main and any number
of routines. Queued service adds no second source caller. -/
inductive Reaches : Caller → Nat → Prop
  | main {id} (edge : Locking.Direct a.original.completed.info .main id) : Reaches .main id
  | routine {owner id} (edge : Locking.Direct a.original.completed.info (.routine owner) id) :
    Reaches (.routine owner) id
  | worker {i id} (edge : id ∈ a.calls i) : Reaches (.worker i) id
  | via {owner next id} (head : Reaches owner next) (tail : Reaches (.routine next) id) :
    Reaches owner id

theorem direct {owner id} :
    a.Reaches owner id ↔ ∃ i, owner = .worker i ∧ id ∈ a.calls i := by
  constructor
  · intro path
    induction path with
    | @main k edge =>
      obtain ⟨pos, limit, called⟩ := edge
      have empty : a.original.completed.info.mainDirectCallees = emptyRoutineSet := a.prefix.main_empty.2.1
      rw [empty] at called
      have index : k - 1 < maxRoutines := by omega
      simp [index, RoutineSet.get, emptyRoutineSet, List.getD_eq_getElem?_getD] at called
    | routine edge => exact (a.no_nested _ _ edge).elim
    | worker edge => exact ⟨_, rfl, edge⟩
    | via _ _ _ tail =>
      obtain ⟨_, impossible, _⟩ := tail
      contradiction
  · rintro ⟨i, rfl, edge⟩
    exact .worker edge

theorem sole_caller (owner : Caller) :
    a.Reaches owner 2 ↔ owner = .worker a.program.worker := by
  rw [a.direct]
  constructor
  · rintro ⟨i, rfl, member⟩
    rcases a.program.orders.2.2.2 i with e | e
    · rw [e]
    · simp [e, a.actual_calls.2] at member
  · rintro rfl
    exact ⟨_, rfl, by simp [a.actual_calls.1]⟩

end Inventory
end Silver.Packages.ProtectedObjects.ScalarWorkers.Admission
