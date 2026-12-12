module

public import Silver.ScalarControlOrdinaryConditional
public import Silver.ScalarControlBlockAppend

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
open Predicate Compose Packages BodyNative ApplicationPackages ControlBlocks

/-- The ordinary Alternative_Body tests ELSIF, then ELSE, then END. The
recursive ELSIF call takes the false facts and all effects from its true
arm. The END-only return leaves the terminator unconsumed. -/
inductive Alternatives (calls : Calls) (scope : Scope) : ApplicationScan → ApplicationScan → Prop
  | done {before} (present : before.scan.position ≠ 0)
      (noElsif : fixedAfter scope.text before.scan.position "elsif" true = 0)
      (noElse : fixedAfter scope.text before.scan.position "else" true = 0)
      (endToken : fixedAfter scope.text before.scan.position "end" true ≠ 0) :
      Alternatives calls scope before before
  | otherwise {before} (present : before.scan.position ≠ 0)
      (noElsif : fixedAfter scope.text before.scan.position "elsif" true = 0)
      (start : before.scan.position < (token scope.text before (.word "else")).scan.position)
      (child : (calls.read scope (token scope.text before (.word "else")) .endOnly).scan.position ≠ 0) :
      Alternatives calls scope before (calls.read scope (token scope.text before (.word "else")) .endOnly)
  | elsif {before} (present : before.scan.position ≠ 0)
      (keyword : fixedAfter scope.text before.scan.position "elsif" true ≠ 0)
      (opening : before.scan.position < (arm calls scope before "elsif").positive.scan.position)
      (body : before.scan.position < (arm calls scope before "elsif").yes.scan.position)
      (rest : Alternatives calls scope (arm calls scope before "elsif").negative (arm calls scope before "elsif").no) :
      Alternatives calls scope before (arm calls scope before "elsif").joined

structure AlternativeLaws (calls : Calls) (scope : Scope) (domain : ApplicationScan → Prop) : Prop where
  source : ∀ a, domain a → calls.alternative scope a = execute calls {scope, before := a} alternativeFunction
  bounded : ∀ a, domain a → a.scan.position ≤ scope.text.length + 1
  closed : ∀ a, domain a → fixedAfter scope.text a.scan.position "elsif" true ≠ 0 →
    a.scan.position < (arm calls scope a "elsif").positive.scan.position →
    a.scan.position < (arm calls scope a "elsif").yes.scan.position → domain (arm calls scope a "elsif").negative

theorem AlternativeLaws.trace {calls scope domain} (laws : AlternativeLaws calls scope domain)
    (before : ApplicationScan) (legal : domain before) (accepted : (calls.alternative scope before).scan.position ≠ 0) :
    Alternatives calls scope before (calls.alternative scope before) := by
  have eqn := (laws.source before legal).trans (alternative_eq calls {scope, before})
  unfold alternative at eqn
  by_cases missing : before.scan.position = 0
  · rw [eqn, ite_eq_left missing] at accepted
    exact False.elim (accepted rfl)
  rw [ite_eq_right missing] at eqn
  by_cases keyword : fixedAfter scope.text before.scan.position "elsif" true ≠ 0
  · rw [ite_eq_left keyword] at eqn
    let a := arm calls scope before "elsif"
    change calls.alternative scope before =
      (if a.positive.scan.position ≤ before.scan.position then Basic.invalid before
       else if a.yes.scan.position ≤ before.scan.position then Basic.invalid before else a.joined) at eqn
    by_cases badStart : a.positive.scan.position ≤ before.scan.position
    · rw [eqn, ite_eq_left badStart] at accepted
      exact False.elim (accepted rfl)
    rw [ite_eq_right badStart] at eqn
    by_cases badBody : a.yes.scan.position ≤ before.scan.position
    · rw [eqn, ite_eq_left badBody] at accepted
      exact False.elim (accepted rfl)
    rw [ite_eq_right badBody] at eqn
    have opening := Nat.lt_of_not_ge badStart
    have body := Nat.lt_of_not_ge badBody
    have legalNext := laws.closed before legal keyword opening body
    have bound := laws.bounded a.negative legalNext
    have advanced : before.scan.position < a.negative.scan.position := body
    have less : scope.text.length + 1 - a.negative.scan.position < scope.text.length + 1 - before.scan.position := by omega
    have success : (calls.alternative scope a.negative).scan.position ≠ 0 := by
      rw [eqn] at accepted
      exact accepted
    have rest := laws.trace a.negative legalNext success
    rw [eqn]
    exact .elsif missing keyword opening body rest
  rw [ite_eq_right keyword] at eqn
  have absent := Classical.not_not.mp keyword
  by_cases otherwise : fixedAfter scope.text before.scan.position "else" true ≠ 0
  · rw [ite_eq_left otherwise] at eqn
    let start := token scope.text before (.word "else")
    change calls.alternative scope before =
      (if start.scan.position ≤ before.scan.position then Basic.invalid before else calls.read scope start .endOnly) at eqn
    by_cases stalled : start.scan.position ≤ before.scan.position
    · rw [eqn, ite_eq_left stalled] at accepted
      exact False.elim (accepted rfl)
    rw [ite_eq_right stalled] at eqn
    rw [eqn] at accepted ⊢
    exact .otherwise missing absent (Nat.lt_of_not_ge stalled) accepted
  rw [ite_eq_right otherwise] at eqn
  by_cases ending : fixedAfter scope.text before.scan.position "end" true ≠ 0
  · rw [ite_eq_left ending] at eqn
    rw [eqn]
    exact .done missing absent (Classical.not_not.mp otherwise) ending
  · rw [eqn, ite_eq_right ending] at accepted
    exact False.elim (accepted rfl)
termination_by scope.text.length + 1 - before.scan.position
decreasing_by assumption

structure BlockReading (file : OriginalFile) (scope : Scope) (static : Bodies)
    (layout : FrameLayout) (lengths : ConditionGrammar file.prefixBytes) (property : Block → Prop)
    (before after : ApplicationScan) : Prop where
  decoded : ∃ code, Composition file scope.ctx scope.catalog static layout lengths before code after ∧ property code

def branchState (s : ApplicationScan) : ActiveFlow × Bool × DirectFields := (s.scan.facts, branchEffects s)

def Arm.Original (file : OriginalFile) (scope : Scope) (static : Bodies) (a : Arm) : Prop :=
  ∃ guard, Control.Original file scope.ctx scope.catalog (fun f => scope.ctx.flow f) static a.tested guard ∧
    guard.thenInput = a.positive ∧ a.negative.scan.facts = guard.condition.whenFalse

theorem arm_original {file : OriginalFile} {calls scope static} {before : ApplicationScan} {keyword : String}
    {g : ConditionGrammar file.prefixBytes} (text : scope.text = file.prefixBytes)
    (native : let a := arm calls scope before keyword; a.condition = Guard.projected scope.ctx scope.catalog g a.tested)
    (valid : g.Valid scope.ctx (fun f => scope.ctx.flow f) static)
    (started : file.first ≤ (arm calls scope before keyword).tested.scan.position)
    (bounded : (arm calls scope before keyword).tested.scan.position ≤ file.prefixBytes.length + 1)
    (compatible : ScalarMetadata.OverlayCompatible scope.ctx.scalarNames scope.ctx.declarationCount before.scan.facts)
    (within : before.scan.facts.path.Bounded)
    (present : (arm calls scope before keyword).positive.scan.position ≠ 0) :
    (arm calls scope before keyword).Original file scope static := by
  let a := arm calls scope before keyword
  have yes : a.positive = Guard.branch file.prefixBytes a.tested a.condition := by
    rw [← text]
    rfl
  have entered : (Guard.branch file.prefixBytes a.tested a.condition).scan.position ≠ 0 := yes ▸ present
  obtain ⟨guard, original, opening, equal, _⟩ := Guard.branch_original native valid started bounded compatible within entered
  exact ⟨guard, original, opening.trans yes.symm, (congrArg ConditionResult.whenFalse equal).symm⟩

theorem Arm.composed {file scope static layout lengths property} {before result : ApplicationScan} {a : Arm}
    (original : a.Original file scope static) (input : branchState a.tested = branchState before)
    (otherwise : branchEffects a.negative = branchEffects a.yes)
    (yes : BlockReading file scope static layout lengths property a.positive a.yes)
    (no : ∃ start, branchState start = branchState a.negative ∧ BlockReading file scope static layout lengths property start a.no)
    (closed : branchState result = branchState a.joined)
    (choice : ∀ g y n, property y → property n → property (.conditional g y n .empty)) :
    BlockReading file scope static layout lengths property before result := by
  obtain ⟨guard, checked, opened, falsePath⟩ := original
  obtain ⟨positive, yesSource, yesProp⟩ := yes.decoded
  obtain ⟨start, negativeStart, ⟨negative, noSource, noProp⟩⟩ := no
  have joined := (congrArg (fun f : ActiveFlow => scope.ctx.flow f) (congrArg Prod.fst closed)).trans (a.join_flow scope.ctx)
  rw [← opened] at yesSource
  have guardOutput := congrArg (fun s : ApplicationScan => s.scan.outputOnInvalid) checked.input
  exact ⟨_, .conditional checked (congrArg Prod.fst input) yesSource noSource ((congrArg Prod.fst negativeStart).trans falsePath) joined
      (.ofBranches guardOutput
        (congrArg Prod.snd input) ((congrArg Prod.snd negativeStart).trans otherwise) (congrArg Prod.snd closed)) .empty,
    choice guard positive negative yesProp noProp⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Ordinary
