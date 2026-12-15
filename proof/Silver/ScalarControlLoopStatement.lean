module

public import Silver.ScalarControlLoopFrame
public import Silver.ScalarControlOrdinaryConditional
public import Silver.ScalarControlBlockAppend

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
open Predicate ApplicationPackages Packages ControlBlocks

inductive ChildCalls : Scanner → Type
  | ordinary (reader : ParseContext → ApplicationScan → BodyStop → ApplicationScan) : ChildCalls .ordinary
  | application (reader : ParseContext → ApplicationScan → BodyStop → Bool → ApplicationScan)
      (valid : ParseContext → BodyScan → Bool) : ChildCalls .application

def ChildCalls.run {file scanner} (calls : ChildCalls scanner) (s : Site file) (r : Result) : ApplicationScan :=
  match calls with
  | .ordinary read => read (s.inner r) (s.enter r) .endOnly
  | .application read _ => read (s.inner r) (s.enter r) .endOnly true

def childAllowed (before inside : ApplicationScan) : Scanner → Bool
  | .ordinary => decide (before.scan.position < inside.scan.position)
  | .application => decide (inside.scan.position ≠ 0)

def outerAllowed {scanner} (calls : ChildCalls scanner) (ctx : ParseContext) (result : ApplicationScan) : Bool :=
  match calls with
  | .ordinary _ => true
  | .application _ valid => valid ctx result.scan

def ending {file} (s : Site file) (r : Result) (inside : ApplicationScan) : ApplicationScan :=
  Ordinary.close file.prefixBytes (s.afterBody r inside) "loop"

noncomputable def statement {file} (scanner : Scanner) (s : Site file) (calls : ChildCalls scanner) : ApplicationScan :=
  match read scanner s with
  | none => Basic.invalid s.before
  | some r =>
    let inside := calls.run s r
    if !childAllowed s.before inside scanner then Basic.invalid s.before else
    let result := ending s r inside
    if result.scan.position ≤ s.before.scan.position ∨ !outerAllowed calls s.ctx result then Basic.invalid s.before
    else result

structure Source {file} (scanner : Scanner) (s : Site file) (calls : ChildCalls scanner) (r : Result)
    (after : ApplicationScan) : Prop where
  opened : read scanner s = some r
  child : childAllowed s.before (calls.run s r) scanner = true
  advanced : s.before.scan.position < after.scan.position
  valid : outerAllowed calls s.ctx after = true
  ended : after = ending s r (calls.run s r)

theorem source {file scanner s calls}
    (accepted : (statement (file := file) scanner s calls).scan.position ≠ 0) :
    ∃ r, Source scanner s calls r (statement scanner s calls) := by
  cases found : read scanner s with
  | none =>
    rw [statement, found] at accepted
    exact False.elim (accepted rfl)
  | some r =>
    let result := ending s r (calls.run s r)
    cases child : childAllowed s.before (calls.run s r) scanner with
    | false =>
      have failed : statement scanner s calls = Basic.invalid s.before := by simp [statement, found, child]
      rw [failed] at accepted
      exact False.elim (accepted rfl)
    | true =>
      have finish : statement scanner s calls =
          (if result.scan.position ≤ s.before.scan.position ∨ !outerAllowed calls s.ctx result
           then Basic.invalid s.before else result) := by
        simp [statement, found, child, result]
      by_cases bad : result.scan.position ≤ s.before.scan.position ∨ !outerAllowed calls s.ctx result
      · rw [finish, ite_eq_left bad] at accepted
        exact False.elim (accepted rfl)
      rw [ite_eq_right bad] at finish
      rw [finish]
      refine ⟨r, found, child, Nat.lt_of_not_ge (fun stalled => bad (.inl stalled)), ?_, rfl⟩
      apply Bool.eq_true_of_ne_false
      intro failed
      exact bad (.inr (by simp only [failed, Bool.not_false]))


theorem Source.exit_fields {file scanner s calls r after} (found : Source (file := file) scanner s calls r after) :
    let inside := calls.run s r
    after.scan.facts = (s.afterBody r inside).scan.facts ∧ after.reads = inside.reads ∧ after.writes = inside.writes ∧
    after.allowProcedureCalls = r.input.allowProcedureCalls ∧ inside.scan.position ≠ 0 := by
  have positive : (ending s r (calls.run s r)).scan.position ≠ 0 := by
    rw [← found.ended]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) found.advanced)
  have entered := @Ordinary.close_present file.prefixBytes (s.afterBody r (calls.run s r)) "loop" positive
  rw [found.ended]
  exact ⟨rfl, rfl, rfl, rfl, entered.1⟩

theorem Source.exit_callees {file scanner s calls r after} (found : Source (file := file) scanner s calls r after) :
    after.directCallees = (calls.run s r).directCallees := found.ended ▸ rfl

theorem Source.observations {file : OriginalFile} {scanner s calls r after header}
    (found : Source (file := file) scanner s calls r after) (checked : Checks s header r) :
    LoopOutput s.ctx s.catalog header s.before (s.enter r) (calls.run s r) after := by
  have entered := congrArg (fun a : ApplicationScan => a.scan.outputOnInvalid) checked.input
  refine ⟨entered, found.ended ▸ rfl, ?_, found.ended ▸ rfl⟩
  change directFields r.input = _
  rw [checked.input]
  cases header <;> rfl

theorem Source.composed {file : OriginalFile} {scanner s calls r after layout header}
    (found : Source (file := file) scanner s calls r after) (checked : Checks s header r)
    (declared : s.ctx.declarationCount ≤ s.ctx.scalarNames.length)
    (space : s.ctx.scalarNames.length + 1 ≤ ArrayBindings.scalarLimit)
    (bodyMode : s.ctx.elaborating = false) (ready : ScalarExpression.BodyReady s.ctx.scalarNames)
    (count : s.before.scan.facts.count = s.ctx.scalarNames.length)
    {innerLengths : ConditionGrammar file.prefixBytes} {code : Block}
    (readers : Statements.ReaderFacts file (s.inner r) s.catalog s.bodies innerLengths)
    (child : Composition file (s.inner r) s.catalog s.bodies layout innerLengths
      (s.enter r) code (calls.run s r)) :
    Composition file s.ctx s.catalog s.bodies layout s.lengths s.before
      (.iteration (s.inner r) (s.ctx.scalarNames.length + 1) header code .empty) after := by
  have analysis := inner_analysis s r declared space
  rw [checked.bounds] at analysis
  refine .iteration checked.operands checked.checked analysis rfl readers
    (checked.entry_flow bodyMode ready count space) child ?_ ?_ .empty
  · rw [found.exit_fields.1]
    exact checked.exit_flow _ bodyMode ready count
  · exact found.observations checked

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Loop
