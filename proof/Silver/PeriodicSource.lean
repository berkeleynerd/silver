module

public import Silver.StaticTaskTraversal
public import Silver.PeriodicSourcePositions

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks
open PackageBindings ApplicationPackageNames Reader
open ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools

set_option maxRecDepth 8192
set_option maxHeartbeats 300000

attribute [local irreducible] Reader.capture Native.scan Reader.decimal

namespace Native.Traversal

theorem ordinary {text info p ds ws} (read : Traversal false text info p ds ws) :
    ∀ w ∈ ws, w.timing = {} := by
  induction read with
  | done => simp
  | step _ row _ _ tail =>
    intro w member
    rcases List.mem_cons.mp member with rfl | later
    · exact (WorkerSpans.source_head row).2.1
    · exact tail w later

theorem singleton {periodic text info p d w}
    (read : Traversal periodic text info p [d] [w]) :
    ∃ after, readBody periodic text p info d = some (w, after) ∧
      footer text after ⟨info.nameFirst, info.nameAfter⟩ = true := by
  cases read with
  | step _ row _ rest =>
    cases rest with
    | done last => exact ⟨_, row, last⟩

end Native.Traversal

namespace Inventory
variable {ctx : Context} {sources : ApplicationUnits.Bundle} (a : Inventory ctx sources)

/-- The first worker determines whether the clock semantics is active.
The original context and complete traversal below establish uniqueness. -/
def periodMS : Nat :=
  (a.original.workers.head?.map (fun w => w.timing.periodMS)).getD 0

theorem ordinary_timing (direct : Reader.selected sources = false) :
    ∀ w ∈ a.original.workers, w.timing = {} := by
  have rows := Native.inventory_traversal a
  rw [direct] at rows
  exact rows.ordinary

private theorem ordinary_period (direct : Reader.selected sources = false) : a.periodMS = 0 := by
  have all := a.ordinary_timing direct
  unfold periodMS
  cases eq : a.original.workers with
  | nil => rfl
  | cons w ws =>
    have zero := all w (by simp [eq])
    simp [zero]

private theorem unambiguous {text start info ds}
    (present : Reader.completions text start info ds true ≠ []) :
    ds.length = 1 ∧ info.protectedRoutineCount = 1 ∧
      unhidden text ⟨info.nameFirst, info.nameAfter⟩ = true ∧
      unhidden text info.protectedObject = true ∧ unhidden text (ds.head?.getD {}) = true := by
  have accepted : restricted text info ds = false := by
    cases bad : restricted text info ds with
    | false => rfl
    | true => simp [Reader.completions, bad] at present
  simp [restricted] at accepted
  exact ⟨accepted.1.1.1.1, accepted.1.1.1.2, accepted.1.1.2, accepted.1.2, accepted.2⟩

private theorem context_clause (selected : Reader.selected sources = true) :
    let start := (sources.units .packageBody).first
    let text := sources.prefix .packageBody
    taskContext text start = withClock text start ∧
      start < withClock text start ∧ withClock text start ≤ text.length + 1 := by
  dsimp only [Reader.selected, taskContext] at selected
  dsimp only [taskContext]
  split at selected
  · rename_i parsed
    exact ⟨ite_eq_left parsed, parsed⟩
  · simp at selected

/-- Data needed by the periodic execution and line/column binding proofs.
Every offset is an offset in the original three-unit bundle. -/
structure PeriodicSource (w : Worker) (after : Nat) : Prop where
  selected : Reader.selected sources = true
  header :
    let start := (sources.units .packageBody).first
    let text := sources.prefix .packageBody
    taskContext text start = withClock text start ∧
      start < withClock text start ∧ withClock text start ≤ text.length + 1
  rows : a.original.workers = [w]
  names : a.original.names = [w.declaration]
  duration : w.timing.periodMS = a.periodMS
  count : a.original.completed.info.protectedRoutineCount = 1
  target : w.target = 1
  call : Reader.Bound (sources.prefix .packageBody) a.original.completed.info w.declaration w
  unshadowed :
    let text := sources.prefix .packageBody
    let info := a.original.completed.info
    unhidden text ⟨info.nameFirst, info.nameAfter⟩ = true ∧
      unhidden text info.protectedObject = true ∧ unhidden text w.declaration = true
  body : readBody true (sources.prefix .packageBody) a.original.completed.globals.position
    a.original.completed.info w.declaration = some (w, after)
  closed : footer (sources.prefix .packageBody) after
    ⟨a.original.completed.info.nameFirst, a.original.completed.info.nameAfter⟩ = true
  captured :
    let text := sources.prefix .packageBody
    let p := word text w.completion.after "is"
    let c := capture Native.plan text p
    WorkerSpans.Sites text p c ∧ c.reserve.value = 15811200 ∧ w.timing = c.timing ∧
      w.objectName = identifier text c.after ∧ c.after ≤ w.objectName.first

private theorem selected_source (selected : Reader.selected sources = true) :
    ∃ w after, a.PeriodicSource w after := by
  have present := a.present
  unfold OriginalPrefix.workers at present
  rw [selected] at present
  obtain ⟨single, count, unit, obj, task⟩ := unambiguous present
  rw [← a.order, List.length_map] at single
  obtain ⟨w, rows⟩ := List.length_eq_one_iff.mp single
  have names : a.original.names = [w.declaration] := by rw [← a.order, rows]; rfl
  have traversal := Native.inventory_traversal a
  rw [selected, rows, names] at traversal
  obtain ⟨after, body, closed⟩ := traversal.singleton
  have call := readBody_sound body
  have target := Nat.le_antisymm (Nat.le_trans call.1.2.1 (Nat.le_of_eq count)) call.1.1
  rw [names] at task
  refine ⟨w, after, selected, context_clause selected, rows, names, ?_, count, target, call,
    ⟨unit, obj, task⟩, body, closed, ?_⟩
  · simp [periodMS, rows]
  · obtain ⟨live, timing, owner, ordered⟩ := WorkerSpans.source_head body
    obtain ⟨sites, margin, head⟩ := WorkerSpans.captured live
    rw [head] at timing owner ordered
    exact ⟨sites, margin, timing, owner, ordered⟩

theorem PeriodicSource.positive {a : Inventory ctx sources} {w after} (h : a.PeriodicSource w after) :
    1 ≤ a.periodMS ∧ a.periodMS ≤ 2147483647 := by
  obtain ⟨sites, _, timing, _⟩ := h.captured
  rw [← h.duration, timing, sites.value]
  exact sites.period.bounded

theorem periodic_iff : a.periodMS ≠ 0 ↔ Reader.selected sources = true := by
  constructor
  · intro positive
    cases h : Reader.selected sources with
    | true => rfl
    | false => exact (positive (a.ordinary_period h)).elim
  · intro selected
    obtain ⟨_, _, source⟩ := a.selected_source selected
    exact Nat.ne_of_gt source.positive.1

theorem periodic_source (active : a.periodMS ≠ 0) :
    ∃ w after, a.PeriodicSource w after :=
  a.selected_source (a.periodic_iff.mp active)

theorem periodic (active : a.periodMS ≠ 0) :
    (1 ≤ a.periodMS ∧ a.periodMS ≤ 2147483647) ∧ a.original.workers.length = 1 ∧
      a.original.completed.info.protectedRoutineCount = 1 ∧ a.barrier = none := by
  obtain ⟨_, _, source⟩ := a.periodic_source active
  refine ⟨source.positive, by rw [source.rows]; rfl, source.count, ?_⟩
  cases h : a.barrier with
  | none => rfl
  | some b =>
    have two : a.original.completed.info.protectedRoutineCount = 2 := (a.barrier_source h).2.count
    rw [source.count] at two
    contradiction

end Inventory
end Silver.Packages.ProtectedObjects.StaticTasks
