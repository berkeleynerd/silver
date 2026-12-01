module

public import Silver.ScalarCallControlCondition
public import Silver.ScalarCallMixedStatements

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
open Predicate Packages ApplicationPackages

/-- Recursive bodies retain both alternatives, including those never taken.
An elsif is a conditional in the false alternative. -/
inductive Block
  | empty
  | basic (head : Statements.Statement) (rest : Block)
  | conditional (arm : Control.Arm) (yes no rest : Block)

def Block.check (ctx : ParseContext) (bodies : Bodies) (flow : Flow) : Block → Option Statements.CheckResult
  | .empty => some ⟨flow, []⟩
  | .basic head rest => do
    let first ← head.check ctx bodies flow
    let tail ← rest.check ctx bodies first.flow
    return ⟨tail.flow, first.obligations ++ tail.obligations⟩
  | .conditional arm yes no rest => do
    let flows ← arm.condition.original.value.term.analyze (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) arm.condition.original.value.entries bodies) flow
    let positive ← yes.check ctx bodies (flows true)
    let negative ← no.check ctx bodies (flows false)
    let tail ← rest.check ctx bodies (positive.flow.join negative.flow)
    return ⟨tail.flow, arm.checks ctx bodies flow ++ positive.obligations ++ negative.obligations ++ tail.obligations⟩

def Block.run (ctx : ParseContext) (env : Statements.Environment) (layout : FrameLayout)
    (state : Statements.Runtime) : Block → Option Statements.Runtime
  | .empty => some state
  | .basic head rest => do
    let next ← head.run ctx env layout state
    rest.run ctx env layout next
  | .conditional arm yes no rest => do
    let truth ← arm.choose ctx (env.functions.bodies state.shared.globals) (state.state layout)
    let next ← if truth then yes.run ctx env layout state else no.run ctx env layout state
    rest.run ctx env layout next

/-- The composition argument uses the original basic readings and the actual
guard outcomes. The native control walk must separately establish its token,
cursor and mask transitions; this relation does not assert that correspondence.
In particular both child bodies are required before their joined continuation. -/
inductive Composition (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    ApplicationScan → Block → ApplicationScan → Prop
  | empty {scan} : Composition file ctx catalog bodies lengths scan .empty scan
  | basic {before middle after head rest}
      (headRead : Statements.StepAt file ctx catalog bodies lengths before head middle)
      (tail : Composition file ctx catalog bodies lengths middle rest after) :
      Composition file ctx catalog bodies lengths before (.basic head rest) after
  | conditional {before testInput yesAfter noInput noAfter joined after : ApplicationScan}
      {arm : Control.Arm} {yes no rest : Block}
      (guard : Control.Original file ctx catalog (fun f => ctx.flow f) bodies testInput arm)
      (incoming : testInput.scan.facts = before.scan.facts)
      (positive : Composition file ctx catalog bodies lengths arm.thenInput yes yesAfter)
      (negative : Composition file ctx catalog bodies lengths noInput no noAfter)
      (falseInput : noInput.scan.facts = arm.condition.whenFalse)
      (join : ctx.flow joined.scan.facts = (ctx.flow yesAfter.scan.facts).join (ctx.flow noAfter.scan.facts))
      (tail : Composition file ctx catalog bodies lengths joined rest after) :
      Composition file ctx catalog bodies lengths before (.conditional arm yes no rest) after

/-- Check every branch on its own reached flow and concatenate all its
obligations before the continuation. This does not depend on running the guard
or on whether a body is reachable in a particular invocation. -/
theorem Composition.checked {file ctx catalog bodies lengths before code after}
    (source : Composition file ctx catalog bodies lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog bodies lengths) :
    ∃ checks, code.check ctx bodies (ctx.flow before.scan.facts) = some ⟨ctx.flow after.scan.facts, checks⟩ ∧
      discharged checks = true := by
  induction source with
  | empty => exact ⟨[], rfl, rfl⟩
  | basic head _ ih =>
    obtain ⟨first, headChecked, headDischarged⟩ := head.checked readers
    obtain ⟨rest, tailChecked, tailDischarged⟩ := ih
    refine ⟨first ++ rest, ?_, ?_⟩
    · simp [Block.check, headChecked, tailChecked]
    · rw [discharged_append, headDischarged, tailDischarged]; rfl
  | @conditional before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join tail ihYes ihNo ihTail =>
    obtain ⟨positiveChecks, positiveChecked, positiveDischarged⟩ := ihYes
    obtain ⟨negativeChecks, negativeChecked, negativeDischarged⟩ := ihNo
    obtain ⟨tailChecks, tailChecked, tailDischarged⟩ := ihTail
    have guardChecked := guard.reading.branches.checked
    have guardDischarged := guard.checked.1
    rw [incoming] at guardChecked guardDischarged
    rw [guard.checked.2.1] at positiveChecked
    rw [falseInput] at negativeChecked
    rw [join] at tailChecked
    refine ⟨arm.checks ctx bodies (ctx.flow before.scan.facts) ++ positiveChecks ++ negativeChecks ++ tailChecks, ?_, ?_⟩
    · simp only [Block.check, guardChecked]
      change (do
        let p ← yes.check ctx bodies (ctx.flow arm.condition.whenTrue)
        let n ← no.check ctx bodies (ctx.flow arm.condition.whenFalse)
        let t ← rest.check ctx bodies (p.flow.join n.flow)
        pure (⟨t.flow, arm.checks ctx bodies (ctx.flow before.scan.facts) ++ p.obligations ++ n.obligations ++ t.obligations⟩ : Statements.CheckResult)) = _
      rw [positiveChecked, negativeChecked]
      change (do
        let t ← rest.check ctx bodies ((ctx.flow yesAfter.scan.facts).join (ctx.flow noAfter.scan.facts))
        pure (⟨t.flow, _ ++ _ ++ _ ++ t.obligations⟩ : Statements.CheckResult)) = _
      rw [tailChecked]
      rfl
    · simp only [discharged_append, guardDischarged, positiveDischarged, negativeDischarged, tailDischarged, Bool.and_self]

/-- Every invocation follows only its selected branch, with the same input,
validity and rejection state used by the guard. Both branch checks remain in
`checked`; execution joins the selected exit before running the continuation. -/
theorem Composition.executed {file ctx catalog lengths before code after}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Composition file ctx catalog (env.functions.bodies reference) lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {state : Statements.Runtime}
    (fits : state.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ out, code.run ctx env layout state = some out ∧ out.Fits ctx layout schema (ctx.flow after.scan.facts) := by
  induction source generalizing state with
  | empty => exact ⟨state, rfl, fits⟩
  | basic head _ ih =>
    obtain ⟨_, next, _, _, firstRun, nextFits⟩ := head.checked_run readers prefixValid valid frame fits
    obtain ⟨out, restRun, final⟩ := ih nextFits
    exact ⟨out, by simp [Block.run, firstRun, restRun], final⟩
  | @conditional before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join tail ihYes ihNo ihTail =>
    have permission : (callerAt ctx).Allows (ctx.flow testInput.scan.facts) (state.state layout) := by
      rw [incoming]
      exact ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
    have inputFits : (ctx.flow testInput.scan.facts).Allows state.inputValid state.input.length
        (state.effects.contains .reject) (state.shared.view layout).integers := by
      rw [incoming]
      exact fits.allowed
    obtain ⟨truth, evaluated, selected⟩ := guard.selectedFlow
      (env.functions.bodies_declarations reference state.shared.globals)
      (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prefixValid).sound fits.globals hit _) permission inputFits
    cases truth with
    | false =>
      have branchFit : state.Fits ctx layout schema (ctx.flow noInput.scan.facts) := by
        rw [falseInput]
        exact ⟨fits.globals, fits.declared, fits.strings, selected, fits.effects⟩
      obtain ⟨next, branchRun, nextFits⟩ := ihNo branchFit
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_right nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, restRun, final⟩ := ihTail joinedFit
      exact ⟨out, by simp [Block.run, evaluated, branchRun, restRun], final⟩
    | true =>
      have branchFit : state.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by
        rw [guard.checked.2.1]
        exact ⟨fits.globals, fits.declared, fits.strings, selected, fits.effects⟩
      obtain ⟨next, branchRun, nextFits⟩ := ihYes branchFit
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_left nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, restRun, final⟩ := ihTail joinedFit
      exact ⟨out, by simp [Block.run, evaluated, branchRun, restRun], final⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
