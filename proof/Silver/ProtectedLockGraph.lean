module

public import Silver.PackageBindings

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Locking
open PackageBindings

/-- Main is the environment task. Every other node is an ordinal in the one
package routine table, including functions that appear in actual expressions. -/
inductive Caller | main | routine (id : Nat)
  deriving DecidableEq

def HasCallee (set : RoutineSet) (id : Nat) : Prop :=
  0 < id ∧ id ≤ maxRoutines ∧ RoutineSet.get set id = true

def Direct (info : Metadata) : Caller → Nat → Prop
  | .main, id => HasCallee info.mainDirectCallees id
  | .routine owner, id => 0 < owner ∧ owner ≤ info.routines.length ∧ HasCallee (info.routineAt owner).directCallees id

def holds (info : Metadata) : Caller → Bool
  | .main => false
  | .routine id => decide (0 < id ∧ id ≤ info.protectedRoutineCount)

private theorem within_bound {set limit id} (bounded : withinCallees set limit = true) (member : HasCallee set id) : id ≤ limit := by
  obtain ⟨positive, capacity, included⟩ := member
  obtain ⟨idx, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have bit := List.all_eq_true.mp bounded idx (List.mem_range.mpr (by omega))
  change (if idx + 1 > limit then !(RoutineSet.get set (idx + 1)) else true) = true at bit
  apply Classical.byContradiction
  intro h
  simp [show idx + 1 > limit from Nat.lt_of_not_ge h, included] at bit

private theorem empty_no_callee (id : Nat) : ¬HasCallee emptyRoutineSet id := by
  rintro ⟨positive, capacity, included⟩
  have within : id - 1 < maxRoutines := by omega
  simp [within, RoutineSet.get, emptyRoutineSet, List.getD_eq_getElem?_getD] at included

private theorem rows_valid {text info} (checked : completeMetadata text info = true)
    {id : Nat} (positive : 0 < id) (active : id ≤ info.routines.length) : routineValid text info id = true := by
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).1
  obtain ⟨index, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 index (List.mem_range.mpr (by omega))

private theorem row_edges {text info owner} (checked : routineValid text info owner = true) :
    withinCallees (info.routineAt owner).directCallees (if owner ≤ info.completed then owner - 1 else 0) = true ∧
    (owner ≤ info.protectedRoutineCount → (info.routineAt owner).directCallees = emptyRoutineSet) := by
  simp only [routineValid, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨earlier, action⟩, _⟩, _⟩, _⟩, _⟩ := checked
  refine ⟨earlier.2, ?_⟩
  intro protectedRow
  simp only [protectedRow, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at action
  exact action.1.1.2

/-- Each call in a completed routine points strictly backwards. Every action
has an empty direct call set, including bodies that Main never reaches. -/
theorem direct_invariant {text info caller id} (checked : completeMetadata text info = true) (edge : Direct info caller id) :
    0 < id ∧ id ≤ info.completed ∧ holds info caller = false ∧
      (∀ owner, caller = .routine owner → id < owner) := by
  have completed := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).2
  cases caller with
  | main =>
    have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1).1
    simp only [validMetadata, Bool.and_eq_true] at valid
    have active : withinCallees info.mainDirectCallees info.completed = true := by
      simp only [protectedHeaderValid, Bool.and_eq_true] at valid
      grind only
    exact ⟨edge.1, within_bound active edge, rfl, by simp⟩
  | routine owner =>
    obtain ⟨positive, present, member⟩ := edge
    have active : owner ≤ info.completed := completed ▸ present
    obtain ⟨limited, closed⟩ := row_edges (rows_valid checked positive present)
    have bound := within_bound (set := (info.routineAt owner).directCallees) (by simpa only [active, ↓reduceIte] using limited) member
    have nextPositive := member.1
    have openLock : ¬owner ≤ info.protectedRoutineCount := by
      intro protectedRow
      exact empty_no_callee id (closed protectedRow ▸ member)
    exact ⟨nextPositive, by omega, by simp [holds, openLock], by rintro _ h; cases h; omega⟩

/-- A path is the stack of still-active callers. Sequential calls after a
return start from the earlier stack, independently of how often an operation
appears in an ordinary branch or loop. -/
inductive Path (info : Metadata) : Caller → List Nat → Prop
  | stop (caller) : Path info caller []
  | call {caller id remaining} (edge : Direct info caller id) (below : Path info (.routine id) remaining) :
      Path info caller (id :: remaining)

def lockDepth (info : Metadata) (caller : Caller) (stack : List Nat) : Nat :=
  ((caller :: stack.map Caller.routine).filter (holds info)).length

theorem path_ceiling {text info caller stack} (checked : completeMetadata text info = true)
    (path : Path info caller stack) : lockDepth info caller stack ≤ 1 := by
  induction path with
  | stop caller => cases e : holds info caller <;> simp [lockDepth, e]
  | call edge _ ih =>
    have outside := (direct_invariant checked edge).2.2.1
    simpa only [lockDepth, List.map_cons, List.filter_cons, outside, Bool.false_eq_true, ↓reduceIte] using ih

theorem protected_cannot_call {text info owner id} (checked : completeMetadata text info = true)
    (locked : holds info (.routine owner) = true) : ¬Direct info (.routine owner) id := by
  intro edge
  exact Bool.noConfusion (locked.symm.trans (direct_invariant checked edge).2.2.1)

/-- An ordinary call inherits its caller's active priority. Entering a protected
action raises the callee to the singleton's priority ceiling for that action. -/
inductive ActivePriority (base ceiling : Nat) (info : Metadata) : Caller → Nat → Prop
  | environment : ActivePriority base ceiling info .main base
  | call {caller priority id} (edge : Direct info caller id)
      (parent : ActivePriority base ceiling info caller priority) :
      ActivePriority base ceiling info (.routine id) (if holds info (.routine id) then ceiling else priority)

theorem ActivePriority.value {text base ceiling info caller priority} (checked : completeMetadata text info = true)
    (active : ActivePriority base ceiling info caller priority) :
    priority = if holds info caller then ceiling else base := by
  induction active with
  | environment => rfl
  | call edge _ ih =>
    have clear := (direct_invariant checked edge).2.2.1
    rw [clear] at ih
    exact congrArg (fun priority => if holds info (.routine _) then ceiling else priority) ih

/-- The priority of the caller on every acquisition meets the ceiling. The
callee then executes at the actual ceiling and has no outgoing call edge. -/
theorem priority_at_acquisition {text base ceiling info caller priority id}
    (checked : completeMetadata text info = true) (ordinaryPriority : base ≤ ceiling)
    (active : ActivePriority base ceiling info caller priority) (entered : Direct info caller id)
    (object : holds info (.routine id) = true) :
    priority ≤ ceiling ∧ ActivePriority base ceiling info (.routine id) ceiling ∧
      ∀ next, ¬Direct info (.routine id) next := by
  have clear := (direct_invariant checked entered).2.2.1
  have inherited := active.value checked
  rw [clear] at inherited
  exact ⟨inherited ▸ ordinaryPriority, by simpa only [object, ↓reduceIte] using ActivePriority.call entered active,
    fun _ => protected_cannot_call checked object⟩

theorem linux_priority : (48 : Nat) ≤ 97 := by decide

end Silver.Packages.ProtectedObjects.Locking
