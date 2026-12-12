module

public import Silver.ScalarControlApplicationFullArmEquation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Compose Packages ApplicationPackages
open Initializers.MainPhysical ConditionNative.Reached
open Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary (OriginalBody Scope)

private theorem full_loop_equation {file w p scope before}
    (s : PhysicalEntry (file := file) w p scope before) :
    let parent : Invocation := ⟨.statement, scope, before⟩
    let site := p.loopSite scope before
    Loop.statement .application site (loopCalls (fullChildrenBelow p parent) scope) =
      Loop.statement .application site (loopCalls (tailOf (fullScan p)) scope) := by
  let parent : Invocation := ⟨.statement, scope, before⟩
  let site := p.loopSite scope before
  change Loop.statement .application site _ = Loop.statement .application site _
  cases header : Loop.read .application site with
  | none => simp only [Loop.statement, header]
  | some r =>
    obtain ⟨_, _, copied⟩ := loop_frame s.place s.entry s.states header
    have same : (loopCalls (fullChildrenBelow p parent) scope).run site r =
        (loopCalls (tailOf (fullScan p)) scope).run site r :=
      below_progress copied.advanced copied.entered.bounded
    let finish := fun inside : ApplicationScan =>
      if !Loop.childAllowed before inside .application then Basic.invalid before else
      let out := Loop.ending site r inside
      if out.scan.position ≤ before.scan.position ∨ !validBody scope.text site.ctx out.scan then Basic.invalid before else out
    simp only [Loop.statement, header]
    exact congrArg finish same

/-- The complete ranked statement and its unguarded child-call form return
the same full scan on the physical entry domain, on success and rejection. -/
theorem full_statement_equation {file} (lib : PhysicalLibrary) (p : OriginalBody file) {scope before}
    (lengths : Ordinary.PhysicalLengths p) (s : PhysicalEntry lib.toPhysicalWorkers p scope before) :
    fullScan p ⟨.statement, scope, before⟩ = fullStatement p (tailOf (fullScan p)) scope before := by
  rw [fullScan_eq]
  let parent : Invocation := ⟨.statement, scope, before⟩
  change fullStatement p (fullChildrenBelow p parent) scope before = _
  unfold fullStatement select
  by_cases zero : before.scan.position = 0
  · rw [ite_eq_left zero]
  rw [ite_eq_right zero]
  by_cases cond : Keyword.conditional.after scope before ≠ 0
  · rw [ite_eq_left cond]
    exact full_conditional_equation lib lengths s cond
  rw [ite_eq_right cond]
  by_cases loop : Keyword.loop.after scope before ≠ 0
  · rw [ite_eq_left loop]
    by_cases locked : scope.catalog.role = .protectedAction
    · rw [ite_eq_left locked]
    rw [ite_eq_right locked]
    exact full_loop_equation s
  · rw [ite_eq_right loop]

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
