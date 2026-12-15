module

public import Silver.ProtectedToolSelection

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
open Packages.ProtectedObjects Locking PackageBindings

/-- In addition to the existing ordered scalar inventory. A routine has a
slot even if unreachable. A protected slot has an additional obligation
identified by the original singleton span and the same one-based ordinal.
Edges refer to syntactic potential callers before producer elimination. -/
inductive Duty
  | elaborate
  | main
  | routine (id : Nat)
  | action (owner : NameSpan) (id : Nat)
  | call (caller : Caller) (target : Nat)
  | acquire (owner : NameSpan) (caller : Caller) (target : Nat)
  deriving DecidableEq

inductive Required (info : Metadata) : Duty → Prop
  | elaborate : Required info .elaborate
  | main : Required info .main
  | routine {id} : 0 < id → id ≤ info.routines.length → Required info (.routine id)
  | action {id} : holds info (.routine id) = true → Required info (.action info.protectedObject id)
  | call {caller id} : Direct info caller id → Required info (.call caller id)
  | acquire {caller id} : Direct info caller id → holds info (.routine id) = true →
      Required info (.acquire info.protectedObject caller id)

def ordinals (n : Nat) : List Nat := (List.range n).map Nat.succ

theorem mem_ordinals {n i : Nat} : i ∈ ordinals n ↔ 0 < i ∧ i ≤ n := by
  simp only [ordinals, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, bound, rfl⟩
    exact ⟨Nat.succ_pos _, bound⟩
  · rintro ⟨positive, bound⟩
    exact ⟨i - 1, by omega, by omega⟩

def callers (info : Metadata) : List Caller :=
  .main :: (ordinals info.routines.length).map Caller.routine

def direct (info : Metadata) (caller : Caller) (target : Nat) : Bool :=
  let selected := fun set => decide (0 < target ∧ target ≤ maxRoutines) && RoutineSet.get set target
  match caller with
  | .main => selected info.mainDirectCallees
  | .routine id =>
    decide (0 < id ∧ id ≤ info.routines.length) && selected (info.routineAt id).directCallees

theorem direct_iff {info caller target} :
    direct info caller target = true ↔ Direct info caller target := by
  cases caller <;> simp only [direct, Direct, HasCallee, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

def edgeDuties (info : Metadata) (caller : Caller) (target : Nat) : List Duty :=
  .call caller target ::
    if holds info (.routine target) then [.acquire info.protectedObject caller target] else []

def duties (info : Metadata) : List Duty :=
  [.elaborate, .main] ++ (ordinals info.routines.length).map Duty.routine ++
    (ordinals info.protectedRoutineCount).map (Duty.action info.protectedObject) ++
    (callers info).flatMap fun caller =>
      ((ordinals maxRoutines).filter (direct info caller)).flatMap (edgeDuties info caller)

private theorem edge_mem {info caller id} (edge : Direct info caller id) {d}
    (member : d ∈ edgeDuties info caller id) : d ∈ duties info := by
  have bounds : caller ∈ callers info ∧ id ∈ ordinals maxRoutines := by
    cases caller with
    | main => exact ⟨List.mem_cons_self, mem_ordinals.mpr ⟨edge.1, edge.2.1⟩⟩
    | routine owner =>
      exact ⟨List.mem_cons_of_mem _ (List.mem_map.mpr
        ⟨owner, mem_ordinals.mpr ⟨edge.1, edge.2.1⟩, rfl⟩),
        mem_ordinals.mpr ⟨edge.2.2.1, edge.2.2.2.1⟩⟩
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨caller, bounds.1,
    List.mem_flatMap.mpr ⟨id, List.mem_filter.mpr ⟨bounds.2, direct_iff.mpr edge⟩, member⟩⟩)

theorem duties_exact {info d} : d ∈ duties info ↔ Required info d := by
  constructor
  · intro member
    rcases List.mem_append.mp member with rows | edges
    · rcases List.mem_append.mp rows with rows | action
      · rcases List.mem_append.mp rows with start | routine
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
          rcases start with rfl | rfl
          · exact .elaborate
          · exact .main
        · obtain ⟨id, active, rfl⟩ := List.mem_map.mp routine
          exact .routine (mem_ordinals.mp active).1 (mem_ordinals.mp active).2
      · obtain ⟨id, active, rfl⟩ := List.mem_map.mp action
        exact .action (decide_eq_true (mem_ordinals.mp active))
    · obtain ⟨caller, _, fromCaller⟩ := List.mem_flatMap.mp edges
      obtain ⟨target, present, obligations⟩ := List.mem_flatMap.mp fromCaller
      have edge := direct_iff.mp (List.mem_filter.mp present).2
      rcases List.mem_cons.mp obligations with rfl | lock
      · exact .call edge
      · split at lock
        · cases List.mem_singleton.mp lock
          exact .acquire edge ‹_›
        · cases lock
  · intro required
    cases required with
    | elaborate => simp [duties]
    | main => simp [duties]
    | routine pos active =>
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, mem_ordinals.mpr ⟨pos, active⟩, rfl⟩)))
    | action locked =>
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨_, mem_ordinals.mpr (of_decide_eq_true locked), rfl⟩))
    | call edge => exact edge_mem edge List.mem_cons_self
    | acquire edge locked => exact edge_mem edge (by simp [edgeDuties, locked])

/-- A finite structural check on the actual final metadata. Its semantic
consequences below also require the corresponding original body reading.
The Boolean checks by themselves make no claims about arbitrary metadata. -/
def Duty.obligation (sources : ApplicationUnits.Bundle) (info : Metadata) : Duty → Semantics.Obligation
  | .elaborate => ⟨.initialization, completeMetadata (text sources) info⟩
  | .main => ⟨.dataFlow, protectedHeaderValid (text sources) info⟩
  | .routine id => ⟨.dataFlow, decide (0 < id ∧ id ≤ info.completed) && routineValid (text sources) info id⟩
  | .action owner id => ⟨.dataFlow, decide (owner = info.protectedObject) && holds info (.routine id) &&
      routineValid (text sources) info id⟩
  | .call caller id => ⟨.dataFlow, direct info caller id && !holds info caller &&
      decide (id ≤ info.completed) && (match caller with | .main => true | .routine owner => decide (id < owner))⟩
  | .acquire owner caller id => ⟨.runTimeSafety, direct info caller id && !holds info caller &&
      holds info (.routine id) && decide (owner = info.protectedObject) && decide ((48 : Nat) ≤ 97)⟩

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

theorem structural (reading : Reading ctx sources) {d} (required : Required reading.metadata d) :
    (d.obligation sources reading.metadata).condition = true := by
  have valid := completeMetadata_valid reading.metadata_complete
  cases required with
  | elaborate => exact reading.metadata_complete
  | main => exact header reading
  | routine positive active =>
    have completed := completeMetadata_count reading.metadata_complete
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨positive, by rw [completed]; exact active⟩,
      validMetadata_routine valid positive active⟩
  | @action id locked =>
    obtain ⟨table⟩ := reading.action_table
    obtain ⟨body, slot⟩ := (table.locked_iff id).mp locked
    have active := (Packages.lookupRoutine_before slot).2
    rw [table.boundary] at active
    have limits := header reading
    simp only [protectedHeaderValid, Bool.and_eq_true, and_assoc] at limits
    have within := (of_decide_eq_true limits.2.2.2.2.1).2
    have row := validMetadata_routine valid (Packages.lookupRoutine_before slot).1 (Nat.le_trans active within)
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl, locked⟩, row⟩
  | @call caller id edge =>
    obtain ⟨_, active, outside, earlier⟩ := direct_invariant reading.metadata_complete edge
    have bit := direct_iff.mpr edge
    simp only [Duty.obligation, bit, outside, Bool.not_false, Bool.true_and, decide_eq_true active]
    cases caller with
    | main => rfl
    | routine owner => exact decide_eq_true (earlier owner rfl)
  | acquire edge locked =>
    have outside := (direct_invariant reading.metadata_complete edge).2.2.1
    simp only [Duty.obligation, direct_iff.mpr edge, outside, locked, Bool.not_false, Bool.true_and,
      decide_true, decide_eq_true linux_priority]

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools.Protected
