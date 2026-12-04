module

public import Silver.ScalarControlGuard
public import Silver.ApplicationPackageFlowJoins

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate BodyNative Compose ApplicationPackages

structure Arm where
  tested : ApplicationScan
  condition : Guard.Result
  positive : ApplicationScan
  yes : ApplicationScan
  negative : ApplicationScan
  no : ApplicationScan

def arm (calls : Calls) (scope : Scope) (before : ApplicationScan) (keyword : String) : Arm :=
  let tested := token scope.text before (.word keyword)
  let cond := calls.condition scope tested.scan.position tested.scan.facts
  let positive := Guard.branch scope.text tested cond
  let yes := calls.read scope positive .arm
  let negative := Guard.negative yes cond
  ⟨tested, cond, positive, yes, negative, calls.alternative scope negative⟩

def Arm.joined (a : Arm) : ApplicationScan := withFacts a.no (a.no.scan.facts.join a.yes.scan.facts)

def close (text : Source) (result : ApplicationScan) (word : String) : ApplicationScan :=
  token text (token text (token text result (.word "end")) (.word word)) (.symbol ";")

def conditional (calls : Calls) (scope : Scope) (before : ApplicationScan) : ApplicationScan :=
  let a := arm calls scope before "if"
  if a.positive.scan.position ≤ before.scan.position then Basic.invalid before
  else if a.yes.scan.position ≤ before.scan.position then Basic.invalid before
  else let result := close scope.text a.joined "if"
       if result.scan.position ≤ before.scan.position then Basic.invalid before else result

def alternative (calls : Calls) (scope : Scope) (before : ApplicationScan) : ApplicationScan :=
  if before.scan.position = 0 then Basic.invalid before
  else if fixedAfter scope.text before.scan.position "elsif" true ≠ 0 then
    let a := arm calls scope before "elsif"
    if a.positive.scan.position ≤ before.scan.position then Basic.invalid before
    else if a.yes.scan.position ≤ before.scan.position then Basic.invalid before else a.joined
  else if fixedAfter scope.text before.scan.position "else" true ≠ 0 then
    let start := token scope.text before (.word "else")
    if start.scan.position ≤ before.scan.position then Basic.invalid before else calls.read scope start .endOnly
  else if fixedAfter scope.text before.scan.position "end" true ≠ 0 then before else Basic.invalid before

theorem conditional_eq (calls : Calls) (s : Frame) :
    execute calls s conditionalFunction = conditional calls s.scope s.before := by
  by_cases first : (arm calls s.scope s.before "if").positive.scan.position ≤ s.before.scan.position
  all_goals by_cases second : (arm calls s.scope s.before "if").yes.scan.position ≤ s.before.scan.position
  all_goals by_cases last : (close s.scope.text (arm calls s.scope s.before "if").joined "if").scan.position ≤ s.before.scan.position
  all_goals simp only [arm, close, Arm.joined, Guard.branch, ApplicationScan.withReadEffect, ApplicationScan.readEffect, Guard.negative, withFacts,
    token, bodyToken, tokenAfter, ShellToken.word, ShellToken.symbol] at first second last
  all_goals simp +instances [execute, conditionalFunction, Command.list, BodyNative.guard, BodyNative.finish,
    command, test, value, facts, stopAt, conditional, arm, close, Arm.joined, Guard.branch, ApplicationScan.withReadEffect, ApplicationScan.readEffect, Guard.negative,
    withFacts, token, bodyToken, tokenAfter, ShellToken.word, ShellToken.symbol, first, second, last]

theorem alternative_eq (calls : Calls) (s : Frame) :
    execute calls s alternativeFunction = alternative calls s.scope s.before := by
  by_cases zero : s.before.scan.position = 0
  · simp +instances [execute, alternativeFunction, BodyNative.guard, command, test, value, alternative, zero]
  by_cases elsif : fixedAfter s.scope.text s.before.scan.position "elsif" true ≠ 0
  · by_cases first : (arm calls s.scope s.before "elsif").positive.scan.position ≤ s.before.scan.position
    all_goals by_cases second : (arm calls s.scope s.before "elsif").yes.scan.position ≤ s.before.scan.position
    all_goals simp only [arm, Guard.branch, ApplicationScan.withReadEffect, ApplicationScan.readEffect, token, bodyToken, tokenAfter, ShellToken.word] at first second
    all_goals simp +instances [execute, alternativeFunction, BodyNative.guard, Command.list, command, test,
      value, facts, stopAt, alternative, arm, Arm.joined, Guard.branch, ApplicationScan.withReadEffect, ApplicationScan.readEffect, Guard.negative, withFacts,
      token, bodyToken, tokenAfter, ShellToken.word, zero, elsif, first, second]
  by_cases otherwise : fixedAfter s.scope.text s.before.scan.position "else" true ≠ 0
  · by_cases stalled : fixedAfter s.scope.text s.before.scan.position "else" true ≤ s.before.scan.position <;>
      simp +instances [execute, alternativeFunction, BodyNative.guard, Command.list, command, test, value,
        stopAt, alternative, token, bodyToken, tokenAfter, ShellToken.word, zero, elsif, otherwise, stalled]
  by_cases closed : fixedAfter s.scope.text s.before.scan.position "end" true ≠ 0 <;>
    simp +instances [execute, alternativeFunction, BodyNative.guard, command, test, value, alternative,
      tokenAfter, ShellToken.word, zero, elsif, otherwise, closed]

theorem close_facts (text : Source) (input : ApplicationScan) (word : String) :
    (close text input word).scan.facts = input.scan.facts ∧
    (close text input word).reads = input.reads ∧ (close text input word).writes = input.writes ∧
    (close text input word).allowProcedureCalls = input.allowProcedureCalls := ⟨rfl, rfl, rfl, rfl⟩

theorem close_present {text : Source} {input : ApplicationScan} {word : String}
    (present : (close text input word).scan.position ≠ 0) : input.scan.position ≠ 0 ∧
    fixedAfter text input.scan.position "end" true ≠ 0 ∧
    fixedAfter text (fixedAfter text input.scan.position "end" true) word true ≠ 0 := by
  have middle := fixedAfter_nonzero present
  have ended := fixedAfter_nonzero middle
  exact ⟨fixedAfter_nonzero ended, ended, middle⟩

theorem conditional_accepted {calls scope before} (accepted : (conditional calls scope before).scan.position ≠ 0) :
    let a := arm calls scope before "if"
    before.scan.position < a.positive.scan.position ∧ before.scan.position < a.yes.scan.position ∧
      a.no.scan.position ≠ 0 ∧ before.scan.position < (close scope.text a.joined "if").scan.position ∧
      conditional calls scope before = close scope.text a.joined "if" := by
  unfold conditional at accepted ⊢
  dsimp only at accepted ⊢
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i first
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i second
      split at accepted
      · exact False.elim (accepted rfl)
      · rename_i last
        simp only [first, second, last, ↓reduceIte]
        exact ⟨Nat.lt_of_not_ge first, Nat.lt_of_not_ge second, (close_present accepted).1,
          Nat.lt_of_not_ge last, trivial⟩

theorem Arm.join_flow (ctx : ParseContext) (a : Arm) :
    ctx.flow a.joined.scan.facts = (ctx.flow a.yes.scan.facts).join (ctx.flow a.no.scan.facts) :=
  (ParseContext.flow_join ctx a.no.scan.facts a.yes.scan.facts).trans (Flow.join_comm ..)

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
