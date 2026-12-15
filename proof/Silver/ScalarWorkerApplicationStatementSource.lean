module

public import Silver.ScalarWorkerApplicationSourceTree
public import Silver.ScalarWorkerApplicationScanner
public import Silver.ScalarControlApplicationFullStatement

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
open Compose Predicate ConditionNative.Reached PackageBindings ApplicationPackages ApplicationPackageBodies
open Initializers.MainPhysical Initializers.MainPhysical.WorkerScanner

/-- The application guard passes the current facts and catalogue to its
condition callback. Both facts come from that call, including on elsif. -/
def Conditional.readArm (c : Conditional) (test : Ordinary.Scope → Nat → ActiveFlow → Guard.Result)
    (child : Tail) (scope : Ordinary.Scope) (state : Statement.Arms) : Option Statement.ReadArm :=
  let start := state.value.scan.position
  let raw := test scope start state.value.scan.facts
  if raw.1.after = 0 then none else
    let effects := state.value.withReadEffect (c.effects.eval state.value raw)
    let entered := {effects with
      scan := {state.value.scan with position := fixedAfter scope.text raw.1.after "then" true, facts := c.taken.eval raw}}
    if entered.scan.position ≤ start then none else
      let branch := c.arm.run child scope entered
      if branch.scan.position = 0 then none else some ⟨branch, state.yes, state.haveYes, c.next.eval raw, start⟩

def Conditional.step (c : Conditional) (test : Ordinary.Scope → Nat → ActiveFlow → Guard.Result)
    (child : Tail) (scope : Ordinary.Scope) (state : Statement.Arms) : Statement.ArmStep :=
  match c.readArm test child scope state with
  | none => .failed
  | some visit => exitArm scope visit

private theorem Conditional.arm_start (c : Conditional) (test child scope state)
    {arm : Statement.ReadArm} (parsed : c.readArm test child scope state = some arm) :
    arm.start = state.value.scan.position := by
  unfold Conditional.readArm at parsed
  dsimp only at parsed
  split at parsed
  · contradiction
  split at parsed
  · contradiction
  split at parsed
  · contradiction
  cases parsed
  rfl

/-- The ELSIF token supplies both strict progress and the source bound.
Every test and nested callback therefore returns or rejects within the
budget used by the command interpreter. -/
theorem Conditional.total (c : Conditional) (test child scope) (state : Statement.Arms) :
    ∃ result, Statement.armsFuel (c.step test child scope) (scope.text.length + 1 - state.value.scan.position + 1) state =
      some result := by
  apply Statement.armsFuel_total (limit := scope.text.length + 1) _ state _ (Nat.le_refl _)
  intro current next moved
  cases parsed : c.readArm test child scope current with
  | none => simp only [Conditional.step, parsed, reduceCtorEq] at moved
  | some arm =>
    simp only [Conditional.step, parsed] at moved
    obtain ⟨advanced, rfl⟩ := exit_continued moved
    rw [c.arm_start test child scope current parsed] at advanced
    exact ⟨advanced, fixedAfter_result_bound scope.text arm.branch.scan.position "elsif" true (by decide)⟩

def Conditional.finish (c : Conditional) (child : Tail) (scope : Ordinary.Scope) (before : ApplicationScan)
    (state : Statement.Arms) : ApplicationScan :=
  let cursor := fixedAfter scope.text state.value.scan.position "else" true
  let branch := if cursor ≠ 0 then c.alternative.run child scope (atPosition state.value cursor) else state.value
  if branch.scan.position = 0 then Basic.invalid before else
    let joined := Ordinary.withFacts branch (branch.scan.facts.join state.yes)
    validate scope before (c.footer.foldl (Ordinary.token scope.text) joined)

def Conditional.execute (c : Conditional) (test : Ordinary.Scope → Nat → ActiveFlow → Guard.Result)
    (child : Tail) (scope : Ordinary.Scope) (input : ApplicationScan) : ApplicationScan :=
  let first := firstArm scope input
  match Statement.armsFuel (c.step test child scope) (scope.text.length + 1 - first.value.scan.position + 1) first with
  | some (some finished) => c.finish child scope input finished
  | _ => Basic.invalid input

theorem Conditional.complete (c : Conditional) (test child scope input) :
    let first := firstArm scope input
    ∃ result, Statement.armsFuel (c.step test child scope) (scope.text.length + 1 - first.value.scan.position + 1) first =
        some result ∧ c.execute test child scope input =
      match result with
      | none => Basic.invalid input
      | some finished => c.finish child scope input finished := by
  obtain ⟨result, reached⟩ := c.total test child scope (firstArm scope input)
  refine ⟨result, reached, ?_⟩
  dsimp only [Conditional.execute]
  rw [reached] <;> cases result <;> rfl

structure Imports (file : OriginalFile) where
  test : Ordinary.Scope → Nat → ActiveFlow → Guard.Result
  bound : Ordinary.Scope → Loop.Site file → Nat → ScalarExpression.Native.FullResult
  basic : Ordinary.Scope → ApplicationScan → ApplicationScan

def physical {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file) : Imports file where
  test := ApplicationScanReader.condition w p
  bound := fun scope s => Loop.Program.boundWorker w (p.native scope) s
  basic := fun scope input => applicationBasicRead w (p.site scope input)

noncomputable def original {file} (p : Ordinary.OriginalBody file) : Imports file where
  test := p.condition
  bound := fun _ s => Counted.read file s.ctx s.catalog s.binder none s.before.scan.facts s.bodies s.lengths
  basic := fun scope input => Packages.ProtectedObjects.ApplicationBasic.read (p.site scope input)

def Action.run {file} (imports : Imports file) (p : Ordinary.OriginalBody file) (child : Tail)
    (scope : Ordinary.Scope) (input : ApplicationScan) : Action → ApplicationScan
  | .branched c => c.execute imports.test child scope input
  | .iteration tree =>
    if scope.catalog.role = .protectedAction then Basic.invalid input else
    let s := p.loopSite scope input
    tree.execute .application s (imports.bound scope s) (loopCalls child scope)
  | .basic => imports.basic scope input

def Dispatch.run {file} (imports : Imports file) (p : Ordinary.OriginalBody file) (child : Tail)
    (scope : Ordinary.Scope) (input : ApplicationScan) : Dispatch → ApplicationScan
  | .selected key action other =>
    if key.after scope input ≠ 0 then action.run imports p child scope input else other.run imports p child scope input
  | .perform action => action.run imports p child scope input

def execute {file} (tree : Dispatch) (imports : Imports file) (p : Ordinary.OriginalBody file) (child : Tail)
    (scope : Ordinary.Scope) (input : ApplicationScan) : ApplicationScan :=
  if input.scan.position = 0 then Basic.invalid input else tree.run imports p child scope input

/-- The same dispatch tree renders the complete current application statement
and executes it with the installed condition, Integer and complete
Application_Basic calls. -/
theorem worker_execution {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file) (child : Tail)
    (scope : Ordinary.Scope) (input : ApplicationScan) :
    execute dispatch (physical w p) p child scope input = ApplicationScanReader.statement w p child scope input := by
  unfold execute ApplicationScanReader.statement select
  by_cases zero : input.scan.position = 0
  · rw [ite_eq_left zero, ite_eq_left zero]
  rw [ite_eq_right zero, ite_eq_right zero]
  unfold dispatch
  simp only [Dispatch.run]
  by_cases guarded : Keyword.conditional.after scope input ≠ 0
  · rw [ite_eq_left guarded, ite_eq_left guarded] <;> rfl
  rw [ite_eq_right guarded, ite_eq_right guarded]
  by_cases iter : Keyword.loop.after scope input ≠ 0
  · rw [ite_eq_left iter, ite_eq_left iter]
    by_cases action : scope.catalog.role = .protectedAction
    · simp only [Action.run, action, ↓reduceIte]
    · simp only [Action.run, action, ↓reduceIte]
      exact Loop.Program.worker w (p.native scope) .application (p.loopSite scope input) (loopCalls child scope)
  · rw [ite_eq_right iter, ite_eq_right iter] <;> rfl

theorem execution {file} (p : Ordinary.OriginalBody file) (child : Tail) (scope : Ordinary.Scope) (input : ApplicationScan) :
    execute dispatch (original p) p child scope input = Application.fullStatement p child scope input := by
  unfold execute Application.fullStatement select
  by_cases zero : input.scan.position = 0
  · rw [ite_eq_left zero, ite_eq_left zero] <;> rfl
  rw [ite_eq_right zero, ite_eq_right zero]
  unfold dispatch
  simp only [Dispatch.run]
  by_cases guarded : Keyword.conditional.after scope input ≠ 0
  · rw [ite_eq_left guarded, ite_eq_left guarded] <;> rfl
  rw [ite_eq_right guarded, ite_eq_right guarded]
  by_cases iter : Keyword.loop.after scope input ≠ 0
  · rw [ite_eq_left iter, ite_eq_left iter]
    by_cases action : scope.catalog.role = .protectedAction
    · simp only [Action.run, action, ↓reduceIte]
    · simp only [Action.run, action, ↓reduceIte]
      exact Loop.Program.execution .application (p.loopSite scope input) (loopCalls child scope)
  · rw [ite_eq_right iter, ite_eq_right iter] <;> rfl

theorem worker_transition {file} (w : PhysicalWorkers) (p : Ordinary.OriginalBody file)
    (sub : Invocation → ApplicationScan) (scope : Ordinary.Scope) (input : ApplicationScan) :
    ApplicationScanReader.transition w p sub ⟨.statement, scope, input⟩ =
      execute dispatch (physical w p) p (tailOf sub) scope input :=
  (worker_execution w p (tailOf sub) scope input).symm

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application.StatementSource
