module

public import Silver.ScalarControlApplicationFullTailEquation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageBodies
open Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

noncomputable def fullChildrenBelow {file} (p : OriginalBody file) (parent : Invocation) : Tail :=
  tailOf (below file parent (fullScan p))

private theorem full_read_arm_at {file} (p : OriginalBody file) (parent : Invocation) (scope : Scope)
    (state : Statement.Arms) (text : scope.text = file.prefixBytes)
    (later : parent.before.scan.position ≤ state.value.scan.position) :
    readArm p (fullChildrenBelow p parent) scope state = readArm p (tailOf (fullScan p)) scope state := by
  let cond := tested p scope state
  let positive := positiveScan p scope state
  let record := fun branch : ApplicationScan => if branch.scan.position = 0 then none else
    some (⟨branch, state.yes, state.haveYes, cond.1.whenFalse, state.value.scan.position⟩ : Statement.ReadArm)
  change (if cond.1.after = 0 then none else if positive.scan.position ≤ state.value.scan.position then none else
    record (fullChildrenBelow p parent scope positive .arm true)) =
    (if cond.1.after = 0 then none else if positive.scan.position ≤ state.value.scan.position then none else
    record (tailOf (fullScan p) scope positive .arm true))
  by_cases failed : cond.1.after = 0
  · simp only [failed, ite_true]
  simp only [failed, ite_false]
  by_cases stalled : positive.scan.position ≤ state.value.scan.position
  · simp only [stalled, ite_true]
  simp only [stalled, ite_false]
  have lim : positive.scan.position ≤ file.prefixBytes.length + 1 := by
    rw [← text]
    exact fixedAfter_result_bound _ _ "then" true (by decide)
  exact congrArg record (below_progress (routine := .tail .arm true)
    (Nat.lt_of_le_of_lt later (Nat.lt_of_not_ge stalled)) lim)

/-- Later arm cursors retain native flow and the complete physical entry,
including the state-declaration order used by nested loop frames. -/
structure FullArmCursor {file} (w : PhysicalWorkers) (p : OriginalBody file) (scope : Scope)
    (parent : Invocation) (value : ApplicationScan) : Prop where
  ready : PhysicalEntry w p scope value
  later : parent.before.scan.position ≤ value.scan.position

private theorem FullArmCursor.nextKeyword {file w p scope parent value}
    (cursor : FullArmCursor (file := file) w p scope parent value)
    (word : String) (nonempty : word.toList ≠ []) (present : fixedAfter scope.text value.scan.position word true ≠ 0) :
    FullArmCursor w p scope parent (atPosition value (fixedAfter scope.text value.scan.position word true)) := by
  obtain ⟨entry, advanced⟩ := at_keyword cursor.ready.entry word nonempty present
  exact ⟨{cursor.ready with entry, states := cursor.ready.states.forward (Nat.le_of_lt advanced)},
    Nat.le_trans cursor.later (Nat.le_of_lt advanced)⟩

private theorem full_scan_tail_sound {file p scope} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p) :
    FullTailSound lib.toPhysicalWorkers p (tailOf (fullScan p)) scope :=
  fun {before stop required} s accepted =>
    (fullScan_result lib p ⟨.tail stop required, scope, before⟩ lengths p.layout s accepted).1

private theorem full_arm_cursor {file p scope parent state} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p)
    (current : FullArmCursor lib.toPhysicalWorkers p scope parent state.value) :
    match armStep p (tailOf (fullScan p)) scope state with
    | .failed => True
    | .continued next | .finished next => FullArmCursor lib.toPhysicalWorkers p scope parent next.value := by
  cases found : readArm p (tailOf (fullScan p)) scope state with
  | none => simp only [armStep, found]
  | some item =>
    simp only [armStep, found]
    have visited := visit found
    obtain ⟨_, frame, yes, falseFlow⟩ := full_visit visited current.ready lengths (full_scan_tail_sound lib lengths)
    let neg := negativeScan item
    have forward := Nat.le_trans (Nat.le_of_lt visited.advances) yes.forward
    have no : FullArmCursor lib.toPhysicalWorkers p scope parent neg :=
      ⟨{current.ready with
          entry := frame.otherwise neg rfl yes.ready.entry.started yes.ready.entry.bounded
          states := current.ready.states.forward forward
          flow := falseFlow},
        Nat.le_trans current.later forward⟩
    cases action : exitArm scope item with
    | failed => trivial
    | finished next =>
      rw [(exit_done action).2]
      exact no
    | continued next =>
      obtain ⟨adv, selected⟩ := exit_continued action
      rw [selected]
      exact no.nextKeyword "elsif" (by decide) (Nat.ne_of_gt (Nat.zero_lt_of_lt adv))

private theorem full_arm_iterations {file p scope parent} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p) (n : Nat)
    (state : Statement.Arms) (current : FullArmCursor lib.toPhysicalWorkers p scope parent state.value) :
    let small := armStep p (fullChildrenBelow p parent) scope
    let actual := armStep p (tailOf (fullScan p)) scope
    Statement.armsFuel small n state = Statement.armsFuel actual n state ∧
      ∀ finish, Statement.armsFuel actual n state = some (some finish) →
        FullArmCursor lib.toPhysicalWorkers p scope parent finish.value := by
  induction n generalizing state with
  | zero => exact ⟨rfl, fun _ impossible => False.elim (by contradiction)⟩
  | succ n ih =>
    have same : armStep p (fullChildrenBelow p parent) scope state = armStep p (tailOf (fullScan p)) scope state := by
      unfold armStep
      rw [full_read_arm_at p parent scope state current.ready.entry.text current.later]
    have legal := full_arm_cursor (state := state) lib lengths current
    dsimp only
    simp only [Statement.armsFuel, same]
    cases action : armStep p (tailOf (fullScan p)) scope state with
    | failed => exact ⟨rfl, fun _ impossible => by cases impossible⟩
    | finished next =>
      rw [action] at legal
      exact ⟨rfl, fun finish equal => by cases equal; exact legal⟩
    | continued next =>
      rw [action] at legal
      exact ih next legal

private theorem full_else_at {file w p parent scope state}
    (current : FullArmCursor (file := file) w p scope parent state.value) :
    elseBranch (fullChildrenBelow p parent) scope state = elseBranch (tailOf (fullScan p)) scope state := by
  unfold elseBranch
  dsimp only
  by_cases present : fixedAfter scope.text state.value.scan.position "else" true ≠ 0
  · rw [ite_eq_left present, ite_eq_left present]
    obtain ⟨entered, after⟩ := at_keyword current.ready.entry "else" (by decide) present
    exact below_progress (Nat.lt_of_le_of_lt current.later after) entered.bounded
  · rw [ite_eq_right present, ite_eq_right present]

/-- Rank guards are redundant at every actual full child call, including
failed guards, rejected arm bodies, absent alternatives and failed closes. -/
theorem full_conditional_equation {file p scope before} (lib : PhysicalLibrary)
    (lengths : Ordinary.PhysicalLengths (file := file) p)
    (s : PhysicalEntry lib.toPhysicalWorkers p scope before) (opened : Keyword.conditional.after scope before ≠ 0) :
    let parent : Invocation := ⟨.statement, scope, before⟩
    conditional p (fullChildrenBelow p parent) scope before = conditional p (tailOf (fullScan p)) scope before := by
  let parent : Invocation := ⟨.statement, scope, before⟩
  let first := firstArm scope before
  let fuel := scope.text.length + 1 - first.value.scan.position + 1
  have start : FullArmCursor lib.toPhysicalWorkers p scope parent before := ⟨s, Nat.le_refl _⟩
  have begun : FullArmCursor lib.toPhysicalWorkers p scope parent first.value := start.nextKeyword "if" (by decide) opened
  have proof := full_arm_iterations lib lengths fuel first begun
  change conditional p (fullChildrenBelow p parent) scope before = _
  unfold conditional
  dsimp only
  rw [proof.1]
  cases execution : Statement.armsFuel (armStep p (tailOf (fullScan p)) scope) fuel first with
  | none => rfl
  | some finish =>
    cases finish with
    | none => rfl
    | some next =>
      have yes := full_else_at (state := next) (proof.2 next execution)
      change closeIf (fullChildrenBelow p parent) scope before next = closeIf (tailOf (fullScan p)) scope before next
      unfold closeIf
      rw [yes]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
