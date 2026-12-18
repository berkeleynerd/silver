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

/-- Keep the actual position of a row in its traversal. Prefix workers
consume through their final semicolons, and the suffix must end at EOF. -/
inductive Before (periodic : Bool) (text : Source) (info : Metadata) :
    Nat → List NameSpan → List Worker → Nat → Prop
  | start {p} : Before periodic text info p [] [] p
  | row {p q endPos d ds w ws}
      (parsed : readBody periodic text p info d = some (w, q))
      (rest : Before periodic text info q ds ws endPos) :
      Before periodic text info p (d :: ds) (w :: ws) endPos

structure AtRow (periodic : Bool) (text : Source) (info : Metadata)
    (p : Nat) (ds : List NameSpan) (ws : List Worker) (w : Worker) (after : Nat) : Prop where
  parsed : ∃ before, readBody periodic text before info w.declaration = some (w, after) ∧
    ∃ names left rest right,
      ds = names ++ w.declaration :: rest ∧ ws = left ++ w :: right ∧
      Before periodic text info p names left before ∧ Traversal periodic text info after rest right

theorem at_row {periodic text info p ds ws}
    (rows : Traversal periodic text info p ds ws) (w : Worker) (member : w ∈ ws) :
    ∃ after, AtRow periodic text info p ds ws w after := by
  induction rows with
  | done => contradiction
  | @step p q d ds u us _ parsed bound _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · rw [← bound.2.1] at parsed ⊢
      exact ⟨q, ⟨p, parsed, [], [], ds, us, rfl, rfl, .start, by assumption⟩⟩
    · obtain ⟨after, row⟩ := ih later
      obtain ⟨before, body, names, left, rest, right, namesEq, rowsEq, prior, tail⟩ := row.parsed
      exact ⟨after, ⟨before, body, d :: names, u :: left, rest, right,
        congrArg (d :: ·) namesEq, congrArg (u :: ·) rowsEq, .row parsed prior, tail⟩⟩

theorem ordinary {periodic text info p ds ws} (read : Traversal periodic text info p ds ws)
    (w : Worker) (member : w ∈ ws) (ordinary : (periodic && w.target == 1) = false) :
    w.timing = {} := by
  obtain ⟨_, source⟩ := read.at_row w member
  obtain ⟨_, body, _⟩ := source.parsed
  have parsed := WorkerSpans.source_head body
  rw [ordinary] at parsed
  exact parsed.2.1

end Native.Traversal

namespace Inventory
variable {ctx : Context} {sources : ApplicationUnits.Bundle} (a : Inventory ctx sources)

theorem slot_valid {ws : List Worker} (present : ws ≠ []) :
    timedIndex ws < ws.length := by
  match ws with
  | [] => contradiction
  | [_] | _ :: _ :: _ :: _ => simp [timedIndex]
  | [u, v] => simp only [timedIndex, List.length_cons, List.length_nil]; split <;> decide

def timingSlot : Fin a.original.workers.length := ⟨timedIndex a.original.workers, slot_valid a.present⟩

/-- The clock value and all five locations belong to one row, which
can be second. Zero denotes absence of a clock in the entire traversal. -/
def periodMS : Nat := (a.worker a.timingSlot).timing.periodMS

def owner (_active : a.periodMS ≠ 0) : Fin a.original.workers.length := a.timingSlot

theorem owner_val (active : a.periodMS ≠ 0) :
    (a.owner active).val = timedIndex a.original.workers := rfl

theorem owner_duration (active : a.periodMS ≠ 0) :
    (a.worker (a.owner active)).timing.periodMS = a.periodMS := rfl

theorem ordinary_timing (direct : Reader.selected sources = false) :
    ∀ w ∈ a.original.workers, w.timing = {} :=
  fun w member => (Native.inventory_traversal a).ordinary w member (by simp [direct])

private theorem ordinary_period (direct : Reader.selected sources = false) : a.periodMS = 0 := by
  have all := a.ordinary_timing direct
  unfold periodMS worker
  rw [all _ (List.get_mem _ a.timingSlot)]

private theorem slot_live {ws : List Worker} (present : ws ≠ [])
    (count : ws.length = 1 ∨ ws.length = 2) (w : Worker) (member : w ∈ ws)
    (live : w.timing.periodMS ≠ 0) :
    (ws.get ⟨timedIndex ws, slot_valid present⟩).timing.periodMS ≠ 0 := by
  match ws with
  | [] => contradiction
  | [u] =>
    obtain rfl := List.mem_singleton.mp member
    exact live
  | [u, v] =>
    by_cases first : u.timing.periodMS = 0
    · rcases List.mem_cons.mp member with rfl | later
      · contradiction
      obtain rfl := List.mem_singleton.mp later
      simp [timedIndex, first, live]
    · simp [timedIndex, first]
  | _ :: _ :: _ :: _ => simp at count

private theorem unambiguous {text start info ds}
    (present : Reader.completions text start info ds true ≠ []) :
    ds.length = info.protectedRoutineCount ∧
      (ds.length = 2 → 1 ≤ word text (info.routineAt 2).specFirst "entry" ∧
        word text (info.routineAt 2).specFirst "entry" ≤ text.length) ∧
      unhidden text ⟨info.nameFirst, info.nameAfter⟩ = true ∧
      unhidden text info.protectedObject = true ∧ ∀ d ∈ ds, unhidden text d = true := by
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

/-- A successful periodic worker puts the constructor arguments,
arithmetic sites, receiver and delay prefix in one lexical execution. -/
def Captured (text : Source) (w : Worker) : Prop :=
  let p := word text w.completion.after "is"
  let c := capture Native.plan text p
  WorkerSpans.Sites text p c ∧ c.reserve.value = 15811200 ∧ w.timing = c.timing ∧
    w.objectName = identifier text c.after ∧ c.after ≤ w.objectName.first

private theorem capture_worker {text p info d w after}
    (body : readBody true text p info d = some (w, after)) (target : w.target = 1) :
    Captured text w := by
  have parsed := WorkerSpans.source_head body
  rw [target, show (true && (1 : Nat) == 1) = true by rfl] at parsed
  obtain ⟨live, timing, owner, ordered⟩ := parsed
  obtain ⟨sites, margin, head⟩ := WorkerSpans.captured live
  rw [head] at timing owner ordered
  exact ⟨sites, margin, timing, owner, ordered⟩

private theorem captured_bounds {text w} (found : Captured text w) :
    1 ≤ w.timing.periodMS ∧ w.timing.periodMS ≤ 2147483647 := by
  obtain ⟨sites, _, timing, _⟩ := found
  rw [timing, sites.value]
  exact sites.period.bounded

theorem periodic_iff : a.periodMS ≠ 0 ↔ Reader.selected sources = true := by
  constructor
  · intro positive
    cases h : Reader.selected sources with
    | true => rfl
    | false => exact (positive (a.ordinary_period h)).elim
  · intro selected
    have present := a.present
    unfold OriginalPrefix.workers at present
    rw [selected] at present
    have count := (unambiguous present).1
    have nonempty := List.length_pos_iff.mpr a.declared
    obtain ⟨i, target⟩ := targeted_all a.called 1 (by decide) (by omega)
    have rows := Native.inventory_traversal a
    rw [selected] at rows
    obtain ⟨_, row⟩ := rows.at_row _ (List.get_mem _ i)
    obtain ⟨_, body, _⟩ := row.parsed
    exact slot_live a.present a.count _ (List.get_mem _ i)
      (Nat.ne_of_gt (captured_bounds (capture_worker body target)).1)

theorem owner_target (active : a.periodMS ≠ 0) : (a.worker (a.owner active)).target = 1 := by
  apply Decidable.byContradiction
  intro other
  have zero := (Native.inventory_traversal a).ordinary (a.worker (a.owner active))
    (List.get_mem _ _) (by simp [other])
  exact active (congrArg Timing.periodMS zero)

private theorem second_barrier (count : a.original.completed.info.protectedRoutineCount = 2)
    (found :
      let text := sources.prefix .packageBody
      let p := (a.original.completed.info.routineAt 2).specFirst
      1 ≤ word text p "entry" ∧ word text p "entry" ≤ text.length) :
    ∃ b, a.barrier = some b := by
  have inside := sources.span_bounds a.original.valid .packageBody
  have shorter : sources.prefix .packageBody <+: sources.pool.take sources.used := by
    apply List.take_prefix_take_left
    omega
  obtain ⟨extra, same⟩ := shorter
  have spelling := WorkerSpans.package_word_extend extra found
  rw [same] at spelling
  have start := WorkerSpans.keyword _ _ _ (Nat.ne_of_gt found.1)
  have length := congrArg List.length same
  rw [List.length_append] at length
  have validSize := a.original.valid.1.2.1
  have yes : a.barrier.isSome = true := by
    apply a.barrier_iff.mpr
    refine ⟨count, ?_, ?_, Nat.pos_of_ne_zero start.1, ?_, ?_⟩
    · omega
    · rw [List.length_take]; omega
    · exact Nat.le_trans start.2 (by omega)
    · exact fun zero => (Nat.ne_of_gt found.1) (spelling.symm.trans zero)
  exact Option.isSome_iff_exists.mp yes

/-- The action count matches the declarations. With two rows the second
introducer is the very entry checked on the complete packed source. -/
theorem periodic (active : a.periodMS ≠ 0) :
    (1 ≤ a.periodMS ∧ a.periodMS ≤ 2147483647) ∧
    ((a.original.workers.length = 1 ∧ a.original.completed.info.protectedRoutineCount = 1 ∧
      a.barrier = none) ∨
     (a.original.workers.length = 2 ∧ a.original.completed.info.protectedRoutineCount = 2 ∧
      ∃ b, a.barrier = some b)) := by
  have selected := a.periodic_iff.mp active
  have rows := Native.inventory_traversal a
  have present := a.present
  unfold OriginalPrefix.workers at present
  rw [selected] at rows present
  obtain ⟨_, row⟩ := rows.at_row (a.worker (a.owner active)) (List.get_mem _ _)
  obtain ⟨_, body, _⟩ := row.parsed
  refine ⟨captured_bounds (capture_worker body (a.owner_target active)), ?_⟩
  obtain ⟨count, entry, _⟩ := unambiguous present
  rw [← a.order, List.length_map] at count entry
  rcases a.count with one | two
  · left
    refine ⟨one, count.symm.trans one, ?_⟩
    cases h : a.barrier with
    | none => rfl
    | some b =>
      have two : a.original.completed.info.protectedRoutineCount = 2 := (a.barrier_source h).2.count
      omega
  · right
    exact ⟨two, count.symm.trans two, a.second_barrier (count.symm.trans two) (entry two)⟩

theorem peer_target (active : a.periodMS ≠ 0) (i : Fin a.original.workers.length)
    (different : i ≠ a.owner active) :
    (a.worker i).target = 2 ∧ (a.worker i).timing = {} := by
  have target : (a.worker i).target = 2 := by
    rcases (a.periodic active).2 with ⟨one, _⟩ | ⟨two, count, _⟩
    · omega
    obtain ⟨j, requested⟩ := targeted_all a.called 2 (by decide) (by omega)
    have peer : j ≠ a.owner active := by
      rintro rfl
      exact absurd ((a.owner_target active).symm.trans requested) (by decide)
    have same : i = j := by omega
    exact same.symm ▸ requested
  exact ⟨target, (Native.inventory_traversal a).ordinary _ (List.get_mem _ i) (by simp [target])⟩

/-- The unique periodic row in the original three-unit bundle. Its index
also selects the timing locations in the native evidence checks. -/
structure PeriodicSource (w : Worker) (after : Nat) : Prop where
  selected : Reader.selected sources = true
  header :
    let start := (sources.units .packageBody).first
    let text := sources.prefix .packageBody
    taskContext text start = withClock text start ∧
      start < withClock text start ∧ withClock text start ≤ text.length + 1
  member : w ∈ a.original.workers
  owner : ∀ active : a.periodMS ≠ 0, a.worker (a.owner active) = w
  duration : w.timing.periodMS = a.periodMS
  target : w.target = 1
  call : Reader.Bound (sources.prefix .packageBody) a.original.completed.info w.declaration w
  unshadowed :
    let text := sources.prefix .packageBody
    let info := a.original.completed.info
    unhidden text ⟨info.nameFirst, info.nameAfter⟩ = true ∧
      unhidden text info.protectedObject = true ∧ ∀ d ∈ a.original.names, unhidden text d = true
  row : Native.Traversal.AtRow true (sources.prefix .packageBody) a.original.completed.info
    a.original.completed.globals.position a.original.names a.original.workers w after
  captured : Captured (sources.prefix .packageBody) w

theorem PeriodicSource.positive {a : Inventory ctx sources} {w after} (h : a.PeriodicSource w after) :
    1 ≤ a.periodMS ∧ a.periodMS ≤ 2147483647 := by
  rw [← h.duration]
  exact captured_bounds h.captured

theorem periodic_source (active : a.periodMS ≠ 0) :
    ∃ w after, a.PeriodicSource w after := by
  have selected := a.periodic_iff.mp active
  have rows := Native.inventory_traversal a
  have present := a.present
  unfold OriginalPrefix.workers at present
  rw [selected] at rows present
  obtain ⟨after, row⟩ := rows.at_row (a.worker (a.owner active)) (List.get_mem _ _)
  obtain ⟨_, body, _⟩ := row.parsed
  exact ⟨_, after, selected, context_clause selected, List.get_mem _ _, fun _ => rfl,
    rfl, a.owner_target active, readBody_sound body, (unambiguous present).2.2,
    row, capture_worker body (a.owner_target active)⟩

private theorem ordered_pair {ws : List Worker} (i : Fin ws.length) (two : ws.length = 2) :
    ∃ j, j ≠ i ∧ (ws = [ws.get i, ws.get j] ∨ ws = [ws.get j, ws.get i]) := by
  match ws with
  | [] | [_] | _ :: _ :: _ :: _ => simp at two
  | [u, v] =>
    let first : Fin [u,v].length := ⟨0, by simp⟩
    let second : Fin [u,v].length := ⟨1, by simp⟩
    have cases : i = first ∨ i = second := by
      have bound := i.isLt
      change i.val < 2 at bound
      by_cases zero : i.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (show i.val = 1 by omega))
    rcases cases with rfl | rfl
    · exact ⟨second, by simp [first, second], .inl rfl⟩
    · exact ⟨first, by simp [first, second], .inr rfl⟩

/-- The report and ALI readers consume an ordered array. Keep the two
orders explicit, including the untimed row and its association to the entry. -/
theorem PeriodicSource.rows {a : Inventory ctx sources} {w after} (source : a.PeriodicSource w after) :
    (a.original.workers = [w] ∧ a.barrier = none) ∨
    ∃ c b, (a.original.workers = [w,c] ∨ a.original.workers = [c,w]) ∧
      c.target = 2 ∧ c.timing = {} ∧ a.barrier = some b := by
  have active := a.periodic_iff.mpr source.selected
  rcases (a.periodic active).2 with ⟨one, _, none⟩ | ⟨two, _, b, present⟩
  · obtain ⟨u, rows⟩ := List.length_eq_one_iff.mp one
    have member := source.member
    rw [rows] at member
    exact Or.inl ⟨by rw [List.mem_singleton.mp member, rows], none⟩
  · obtain ⟨j, different, order⟩ := ordered_pair (a.owner active) two
    obtain ⟨target, timing⟩ := a.peer_target active j different
    change a.original.workers = [a.worker (a.owner active), a.worker j] ∨
      a.original.workers = [a.worker j, a.worker (a.owner active)] at order
    rw [source.owner active] at order
    exact Or.inr ⟨_, b, order, target, timing, present⟩

end Inventory
end Silver.Packages.ProtectedObjects.StaticTasks
