module

public import Silver.ScalarControlApplicationStatement

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose ApplicationPackages ApplicationPackageBodies
open Ordinary (OriginalBody Scope)

noncomputable def tested {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms) :=
  p.condition scope state.value.scan.position state.value.scan.facts

noncomputable def positiveScan {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms) :=
  Guard.branch scope.text state.value (tested p scope state)

theorem positiveScan_permission {file} (p : OriginalBody file) (scope : Scope) (state : Statement.Arms) :
    (positiveScan p scope state).allowProcedureCalls = state.value.allowProcedureCalls := by
  simp only [positiveScan, Guard.branch, ApplicationScan.withReadEffect]

structure Visit {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (state : Statement.Arms)
    (arm : Statement.ReadArm) : Prop where
  condition : (tested p scope state).1.after ≠ 0
  advances : state.value.scan.position < (positiveScan p scope state).scan.position
  called : arm.branch = child scope (positiveScan p scope state) .arm true
  present : arm.branch.scan.position ≠ 0
  prior : arm.yes = state.yes ∧ arm.haveYes = state.haveYes
  otherwise : arm.whenFalse = (tested p scope state).1.whenFalse
  started : arm.start = state.value.scan.position

theorem visit {file p child scope state arm} (read : readArm (file := file) p child scope state = some arm) :
    Visit p child scope state arm := by
  unfold readArm at read
  dsimp only at read
  split at read
  · contradiction
  · rename_i condition
    split at read
    · contradiction
    · rename_i advanced
      split at read
      · contradiction
      · rename_i present
        cases read
        exact ⟨condition, Nat.lt_of_not_ge advanced, rfl, present, ⟨rfl, rfl⟩, rfl, rfl⟩

def accumulated (arm : Statement.ReadArm) : ActiveFlow :=
  if arm.haveYes then arm.yes.join arm.branch.scan.facts else arm.branch.scan.facts

def negativeScan (arm : Statement.ReadArm) := Ordinary.withFacts arm.branch arm.whenFalse

def elsifAfter (scope : Scope) (arm : Statement.ReadArm) := fixedAfter scope.text arm.branch.scan.position "elsif" true

theorem exit_done {scope arm finish} (exit : exitArm scope arm = .finished finish) :
    elsifAfter scope arm = 0 ∧ finish = ⟨negativeScan arm, accumulated arm, true⟩ := by
  unfold exitArm at exit
  dsimp only at exit
  split at exit
  · cases exit
    exact ⟨by assumption, rfl⟩
  · split at exit <;> contradiction

theorem exit_continued {scope arm next} (exit : exitArm scope arm = .continued next) :
    arm.start < elsifAfter scope arm ∧
      next = ⟨atPosition (negativeScan arm) (elsifAfter scope arm), accumulated arm, true⟩ := by
  unfold exitArm at exit
  dsimp only at exit
  split at exit
  · contradiction
  · split at exit
    · contradiction
    · rename_i advance
      cases exit
      exact ⟨Nat.lt_of_not_ge advance, rfl⟩

inductive ArmWalk {file} (p : OriginalBody file) (child : Tail) (scope : Scope) :
    Statement.Arms → Statement.Arms → Prop
  | stop {state arm finish} (source : Visit p child scope state arm) (exit : exitArm scope arm = .finished finish) :
    ArmWalk p child scope state finish
  | more {state arm next finish} (source : Visit p child scope state arm) (again : exitArm scope arm = .continued next)
      (rest : ArmWalk p child scope next finish) : ArmWalk p child scope state finish

theorem arms_walk {file p child scope fuel state finish}
    (run : Statement.armsFuel (armStep (file := file) p child scope) fuel state = some (some finish)) :
    ArmWalk p child scope state finish := by
  induction fuel generalizing state with
  | zero => contradiction
  | succ n ih =>
    rw [Statement.armsFuel] at run
    cases parsed : readArm p child scope state with
    | none => simp [armStep, parsed] at run
    | some arm =>
      simp only [armStep, parsed] at run
      cases next : exitArm scope arm with
      | failed => rw [next] at run; cases run
      | finished value =>
        rw [next] at run
        cases run
        exact .stop (visit parsed) next
      | continued value =>
        rw [next] at run
        exact .more (visit parsed) next (ih run)

/-- Each ELSIF continuation guards the strict advance explicitly, and the
fixed token read bounds it by the same physical source. -/
theorem arms_total {file} (p : OriginalBody file) (child : Tail) (scope : Scope) (state : Statement.Arms) :
    ∃ result, Statement.armsFuel (armStep p child scope) (scope.text.length + 1 - state.value.scan.position + 1) state = some result := by
  apply Statement.armsFuel_total (limit := scope.text.length + 1) _ state _ (Nat.le_refl _)
  intro current next moved
  cases parsed : readArm p child scope current with
  | none => simp only [armStep, parsed, reduceCtorEq] at moved
  | some arm =>
    simp only [armStep, parsed] at moved
    obtain ⟨advanced, rfl⟩ := exit_continued moved
    rw [(visit parsed).started] at advanced
    exact ⟨advanced, fixedAfter_result_bound scope.text arm.branch.scan.position "elsif" true (by decide)⟩

structure Ending (child : Tail) (scope : Scope) (input : ApplicationScan) (finish : Statement.Arms)
    (after : ApplicationScan) : Prop where
  branch : (elseBranch child scope finish).scan.position ≠ 0
  advanced : input.scan.position < after.scan.position
  valid : validBody scope.text scope.ctx after.scan = true
  closing : after = Ordinary.close scope.text
    (Ordinary.withFacts (elseBranch child scope finish) ((elseBranch child scope finish).scan.facts.join finish.yes)) "if"

theorem close_source {child scope before state} (accepted : (closeIf child scope before state).scan.position ≠ 0) :
    Ending child scope before state (closeIf child scope before state) := by
  unfold closeIf at accepted ⊢
  dsimp only at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i branch
    rw [ite_eq_right branch]
    unfold validate at accepted ⊢
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i allowed
      rw [ite_eq_right allowed]
      exact ⟨branch, Nat.lt_of_not_ge (fun h => allowed (.inl h)), Bool.eq_true_of_ne_false (fun h => allowed (.inr (by simp [h]))), rfl⟩

theorem conditional_source {file p child scope before}
    (accepted : (conditional (file := file) p child scope before).scan.position ≠ 0) :
    ∃ finish, ArmWalk p child scope (firstArm scope before) finish ∧
      Ending child scope before finish (conditional p child scope before) := by
  obtain ⟨out, result⟩ := arms_total p child scope (firstArm scope before)
  unfold conditional at accepted ⊢
  dsimp only at accepted ⊢
  rw [result] at accepted ⊢
  cases out with
  | none => exact False.elim (accepted rfl)
  | some finish => exact ⟨finish, arms_walk result, close_source accepted⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
