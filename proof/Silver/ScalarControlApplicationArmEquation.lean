module

public import Silver.ScalarControlApplicationTailEquation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages ApplicationPackageBodies
open Ordinary (OriginalBody Scope)

noncomputable def childrenBelow {file} (p : OriginalBody file) (parent : Invocation) : Tail :=
  tailOf (below file parent (scan p))

private theorem read_arm_at {file} (p : OriginalBody file) (parent : Invocation) (scope : Scope) (state : Statement.Arms)
    (text : scope.text = file.prefixBytes) (later : parent.before.scan.position ≤ state.value.scan.position) :
    readArm p (childrenBelow p parent) scope state = readArm p (tailOf (scan p)) scope state := by
  let cond := tested p scope state
  let positive := positiveScan p scope state
  let record := fun branch : ApplicationScan => if branch.scan.position = 0 then none else
    some (⟨branch, state.yes, state.haveYes, cond.1.whenFalse, state.value.scan.position⟩ : Statement.ReadArm)
  change (if cond.1.after = 0 then none else if positive.scan.position ≤ state.value.scan.position then none else
    record (childrenBelow p parent scope positive .arm true)) =
    (if cond.1.after = 0 then none else if positive.scan.position ≤ state.value.scan.position then none else
    record (tailOf (scan p) scope positive .arm true))
  by_cases failed : cond.1.after = 0
  · simp only [failed, ite_true]
  simp only [failed, ite_false]
  by_cases stalled : positive.scan.position ≤ state.value.scan.position
  · simp only [stalled, ite_true]
  simp only [stalled, ite_false]
  have lim : positive.scan.position ≤ file.prefixBytes.length + 1 := by
    rw [← text]
    exact fixedAfter_result_bound _ _ "then" true (by decide)
  exact congrArg record (below_progress (routine := .tail .arm true) (Nat.lt_of_le_of_lt later (Nat.lt_of_not_ge stalled)) lim)

structure ArmCursor {file} (p : OriginalBody file) (scope : Scope) (parent : Invocation) (value : ApplicationScan) : Prop where
  entry : p.Entry scope value
  states : PriorStates scope value
  later : parent.before.scan.position ≤ value.scan.position

private theorem ArmCursor.nextKeyword {file p scope parent value} (cursor : ArmCursor (file := file) p scope parent value)
    (word : String) (nonempty : word.toList ≠ []) (present : fixedAfter scope.text value.scan.position word true ≠ 0) :
    ArmCursor p scope parent (atPosition value (fixedAfter scope.text value.scan.position word true)) := by
  obtain ⟨entry, advanced⟩ := at_keyword cursor.entry word nonempty present
  exact ⟨entry, cursor.states.forward (Nat.le_of_lt advanced), Nat.le_trans cursor.later (Nat.le_of_lt advanced)⟩

private theorem full_tail_sound {file p scope} (family : Family (file := file) p scope) :
    TailSound p (tailOf (scan p)) scope :=
  fun {_ _ _} entry states accepted => (body_reading p family entry states accepted).1

private theorem arm_cursor {file p scope parent state} (family : Family (file := file) p scope)
    (current : ArmCursor p scope parent state.value) :
    match armStep p (tailOf (scan p)) scope state with
    | .failed => True
    | .continued next | .finished next => ArmCursor p scope parent next.value := by
  cases found : readArm p (tailOf (scan p)) scope state with
  | none => simp only [armStep, found]
  | some item =>
    simp only [armStep, found]
    have visited := visit found
    obtain ⟨_, frame, yes⟩ := visited.positive_body family current.entry current.states (full_tail_sound family)
    let neg := negativeScan item
    have forward := Nat.le_trans (Nat.le_of_lt visited.advances) yes.forward
    have no : ArmCursor p scope parent neg :=
      ⟨frame.otherwise neg rfl yes.entry.started yes.entry.bounded, current.states.forward forward, Nat.le_trans current.later forward⟩
    cases action : exitArm scope item with
    | failed => trivial
    | finished next =>
      rw [(exit_done action).2]
      exact no
    | continued next =>
      obtain ⟨adv, selected⟩ := exit_continued action
      rw [selected]
      exact no.nextKeyword "elsif" (by decide) (Nat.ne_of_gt (Nat.zero_lt_of_lt adv))

private theorem arm_iterations {file p scope parent} (family : Family (file := file) p scope) (n : Nat)
    (state : Statement.Arms) (current : ArmCursor p scope parent state.value) :
    let small := armStep p (childrenBelow p parent) scope
    let actual := armStep p (tailOf (scan p)) scope
    Statement.armsFuel small n state = Statement.armsFuel actual n state ∧
      ∀ finish, Statement.armsFuel actual n state = some (some finish) → ArmCursor p scope parent finish.value := by
  induction n generalizing state with
  | zero => exact ⟨rfl, fun _ impossible => False.elim (by contradiction)⟩
  | succ n ih =>
    have same : armStep p (childrenBelow p parent) scope state = armStep p (tailOf (scan p)) scope state := by
      unfold armStep
      rw [read_arm_at p parent scope state current.entry.text current.later]
    have legal := arm_cursor (state := state) family current
    dsimp only
    simp only [Statement.armsFuel, same]
    cases action : armStep p (tailOf (scan p)) scope state with
    | failed => exact ⟨rfl, fun _ impossible => by cases impossible⟩
    | finished next =>
      rw [action] at legal
      exact ⟨rfl, fun finish equal => by cases equal; exact legal⟩
    | continued next =>
      rw [action] at legal
      exact ih next legal

private theorem else_at {file p parent scope state} (current : ArmCursor (file := file) p scope parent state.value) :
    elseBranch (childrenBelow p parent) scope state = elseBranch (tailOf (scan p)) scope state := by
  unfold elseBranch
  dsimp only
  by_cases present : fixedAfter scope.text state.value.scan.position "else" true ≠ 0
  · rw [ite_eq_left present, ite_eq_left present]
    obtain ⟨entered, after⟩ := at_keyword current.entry "else" (by decide) present
    exact below_progress (Nat.lt_of_le_of_lt current.later after) entered.bounded
  · rw [ite_eq_right present, ite_eq_right present]

/-- Every invoked child lies below the original statement rank, whether a
guard fails, its body rejects, the alternative is absent, or the close fails. -/
theorem conditional_equation {file p scope before} (family : Family (file := file) p scope)
    (entry : p.Entry scope before) (states : PriorStates scope before) (opened : Keyword.conditional.after scope before ≠ 0) :
    let parent : Invocation := ⟨.statement, scope, before⟩
    conditional p (childrenBelow p parent) scope before = conditional p (tailOf (scan p)) scope before := by
  let parent : Invocation := ⟨.statement, scope, before⟩
  let first := firstArm scope before
  let fuel := scope.text.length + 1 - first.value.scan.position + 1
  have start : ArmCursor p scope parent before := ⟨entry, states, Nat.le_refl _⟩
  have begun : ArmCursor p scope parent first.value := start.nextKeyword "if" (by decide) opened
  have proof := arm_iterations family fuel first begun
  change conditional p (childrenBelow p parent) scope before = _
  unfold conditional
  dsimp only
  rw [proof.1]
  cases execution : Statement.armsFuel (armStep p (tailOf (scan p)) scope) fuel first with
  | none => rfl
  | some finish =>
    cases finish with
    | none => rfl
    | some next =>
      have yes := else_at (state := next) (proof.2 next execution)
      change closeIf (childrenBelow p parent) scope before next = closeIf (tailOf (scan p)) scope before next
      unfold closeIf
      rw [yes]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
