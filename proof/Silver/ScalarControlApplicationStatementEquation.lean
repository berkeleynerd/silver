module

public import Silver.ScalarControlApplicationArmEquation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages
open Ordinary (OriginalBody Scope)

private theorem loop_equation {file p scope before} (family : Family (file := file) p scope)
    (entry : p.Entry scope before) (states : PriorStates scope before) :
    let parent : Invocation := ⟨.statement, scope, before⟩
    let site := p.loopSite scope before
    Loop.statement .application site (loopCalls (childrenBelow p parent) scope) =
      Loop.statement .application site (loopCalls (tailOf (scan p)) scope) := by
  let parent : Invocation := ⟨.statement, scope, before⟩
  let site := p.loopSite scope before
  change Loop.statement .application site _ = Loop.statement .application site _
  cases header : Loop.read .application site with
  | none => simp only [Loop.statement, header]
  | some r =>
    obtain ⟨h, frame, copied⟩ := loop_frame family entry states header
    have same : (loopCalls (childrenBelow p parent) scope).run site r = (loopCalls (tailOf (scan p)) scope).run site r :=
      below_progress copied.advanced copied.entered.bounded
    let finish := fun inside : ApplicationScan =>
      if !Loop.childAllowed before inside .application then Basic.invalid before else
      let out := Loop.ending site r inside
      if out.scan.position ≤ before.scan.position ∨ !validBody scope.text site.ctx out.scan then Basic.invalid before else out
    simp only [Loop.statement, header]
    exact congrArg finish same

/-- Removing the rank guards at all actual child calls leaves both rejected
and successful statement results identical on the physical reader domain. -/
theorem statement_equation {file} (p : OriginalBody file) {scope before}
    (family : Family p scope) (entry : p.Entry scope before) (states : PriorStates scope before) :
    scan p ⟨.statement, scope, before⟩ = statement p (tailOf (scan p)) scope before := by
  rw [scan_eq]
  let parent : Invocation := ⟨.statement, scope, before⟩
  change statement p (childrenBelow p parent) scope before = _
  unfold statement select
  by_cases zero : before.scan.position = 0
  · rw [ite_eq_left zero]
    rfl
  rw [ite_eq_right zero]
  by_cases cond : Keyword.conditional.after scope before ≠ 0
  · rw [ite_eq_left cond]
    exact conditional_equation family entry states cond
  rw [ite_eq_right cond]
  by_cases loop : Keyword.loop.after scope before ≠ 0
  · rw [ite_eq_left loop]
    by_cases locked : scope.catalog.role = .protectedAction
    · rw [ite_eq_left locked]
      rfl
    rw [ite_eq_right locked]
    exact loop_equation family entry states
  · rw [ite_eq_right loop]
    rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
