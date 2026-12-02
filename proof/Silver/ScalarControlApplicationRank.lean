module

public import Silver.ScalarControlApplicationExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Predicate Packages ApplicationPackages
open Ordinary (OriginalBody Scope)

/-- The two second components of the native Subprogram_Variant declarations. -/
inductive Routine | statement | tail (stop : BodyStop) (required : Bool)

def Routine.rank : Routine → Nat | .statement => 1 | .tail _ _ => 2

structure Invocation where
  routine : Routine
  scope : Scope
  before : ApplicationScan

def Invocation.weight (invocation : Invocation) (file : OriginalFile) :=
  3 * (file.prefixBytes.length + 1 - invocation.before.scan.position) + invocation.routine.rank

theorem Invocation.progress {file : OriginalFile} {parent child : Invocation}
    (advance : parent.before.scan.position < child.before.scan.position)
    (bounded : child.before.scan.position ≤ file.prefixBytes.length + 1) : child.weight file < parent.weight file := by
  have rank : child.routine.rank ≤ 2 := by cases child.routine <;> simp [Routine.rank]
  unfold weight
  omega

theorem Invocation.stage {file : OriginalFile} {parent child : Invocation}
    (position : child.before.scan.position = parent.before.scan.position) (lower : child.routine.rank < parent.routine.rank) :
    child.weight file < parent.weight file := by simp only [weight, position]; omega

def below (file : OriginalFile) (parent : Invocation) (run : Invocation → ApplicationScan) (child : Invocation) : ApplicationScan :=
  if child.weight file < parent.weight file then run child else Basic.invalid child.before

def stepOf (run : Invocation → ApplicationScan) : Reader := fun scope before => run ⟨.statement, scope, before⟩

def tailOf (run : Invocation → ApplicationScan) : Tail :=
  fun scope before stop required => run ⟨.tail stop required, scope, before⟩

noncomputable def transition {file} (p : OriginalBody file) (sub : Invocation → ApplicationScan) (site : Invocation) : ApplicationScan :=
  match site.routine with
  | .statement => statement p (tailOf sub) site.scope site.before
  | .tail stop required => tail (stepOf sub) site.scope site.before stop required

noncomputable def scan {file} (p : OriginalBody file) (site : Invocation) : ApplicationScan :=
  transition p (fun child => if child.weight file < site.weight file then scan p child else Basic.invalid child.before) site
termination_by site.weight file

theorem scan_eq {file} (p : OriginalBody file) (site : Invocation) :
    scan p site = transition p (below file site (scan p)) site := by rw [scan]; rfl

def Outcome {file} (p : OriginalBody file) (site : Invocation) (out : ApplicationScan) : Prop :=
  Success p site.scope site.before out ∧ match site.routine with
  | .statement => site.before.scan.position < out.scan.position
  | .tail stop required => atBodyStop file.prefixBytes out.scan.position stop = true ∧
    (required = true → site.before.scan.position < out.scan.position)

private theorem transition_result {file} (p : OriginalBody file) (run : Invocation → ApplicationScan) (site : Invocation)
    (prior : ∀ child frame, Family (p.withLayout frame) child.scope → (p.withLayout frame).Entry child.scope child.before →
      PriorStates child.scope child.before → (run child).scan.position ≠ 0 → Outcome (p.withLayout frame) child (run child))
    (frame : FrameLayout) (family : Family (p.withLayout frame) site.scope)
    (entry : (p.withLayout frame).Entry site.scope site.before) (states : PriorStates site.scope site.before)
    (accepted : (transition p run site).scan.position ≠ 0) : Outcome (p.withLayout frame) site (transition p run site) := by
  cases site with
  | mk routine scope before =>
    cases routine with
    | statement =>
      apply statement_result family _ entry states accepted
      intro layout inner localFamily input stop required environment earlier positive
      exact (prior ⟨.tail stop required, inner, input⟩ layout localFamily environment earlier positive).1
    | tail stop required =>
      apply tail_result _ entry states accepted
      intro input environment earlier positive
      exact prior ⟨.statement, scope, input⟩ frame family environment earlier positive

/-- The actual ranked entry reconstructs every statement and nested body,
for any program length and with the native incoming call flag. -/
theorem scan_result {file} (p : OriginalBody file) (site : Invocation) (frame : FrameLayout)
    (family : Family (p.withLayout frame) site.scope) (entry : (p.withLayout frame).Entry site.scope site.before)
    (states : PriorStates site.scope site.before) (accepted : (scan p site).scan.position ≠ 0) :
    Outcome (p.withLayout frame) site (scan p site) := by
  rw [scan_eq] at accepted ⊢
  apply transition_result p _ site _ frame family entry states accepted
  intro child layout childFamily entered earlier positive
  by_cases smaller : child.weight file < site.weight file
  · have equal : below file site (scan p) child = scan p child := ite_eq_left smaller
    rw [equal] at positive ⊢
    exact scan_result p child layout childFamily entered earlier positive
  · have dropped : below file site (scan p) child = Basic.invalid child.before := ite_eq_right smaller
    rw [dropped] at positive
    exact False.elim (positive rfl)
termination_by site.weight file

noncomputable def body {file} (p : OriginalBody file) (scope : Scope) (before : ApplicationScan) (stop : BodyStop) (required : Bool) :=
  scan p ⟨.tail stop required, scope, before⟩

theorem body_reading {file} (p : OriginalBody file) {scope before stop required}
    (family : Family p scope) (entry : p.Entry scope before) (states : PriorStates scope before)
    (accepted : (body p scope before stop required).scan.position ≠ 0) :
    let out := body p scope before stop required
    Success p scope before out ∧ atBodyStop file.prefixBytes out.scan.position stop = true ∧
      (required = true → before.scan.position < out.scan.position) :=
  scan_result p ⟨.tail stop required, scope, before⟩ p.layout family entry states accepted

/-- Instantiate the reached local and completed library procedure prefixes at
the actual runtime table. Disabled callers retain an entirely procedure-free
block, including every conditional arm and nested loop. -/
theorem body_calls {file} (p : OriginalBody file) {scope before stop required env}
    (family : Family p scope) (entry : p.Entry scope before) (states : PriorStates scope before)
    (tables : scope.tables.Matches env) (accepted : (body p scope before stop required).scan.position ≠ 0) :
    let out := body p scope before stop required
    (∃ code, ControlBlocks.Composition file scope.ctx scope.catalog (p.sources.bodies scope.catalog) p.layout
      (p.sources.lengths [] scope.ctx) before code out ∧ code.LoopScopes scope.ctx ∧ code.LocalBinders p.layout ∧
      ((before.allowProcedureCalls = false ∨ (scope.catalog.role = .closedLocal ∧ scope.procedures.items = [])) →
        code.NoProcedures) ∧ code.CallsMatch env) ∧ out.allowProcedureCalls = before.allowProcedureCalls ∧
      p.Entry scope out ∧ atBodyStop file.prefixBytes out.scan.position stop = true ∧
      before.scan.position ≤ out.scan.position ∧ (required = true → before.scan.position < out.scan.position) := by
  obtain ⟨result, stopped, requiredAdvance⟩ := body_reading p family entry states accepted
  exact ⟨result.reading.calls tables, result.flag, result.entry, stopped, result.forward, requiredAdvance⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
