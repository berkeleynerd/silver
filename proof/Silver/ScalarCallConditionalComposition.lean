module

public import Silver.ScalarCallControlCondition
public import Silver.ScalarCallStatementProgress
public import Silver.ScalarCallLoopHeader

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
open Predicate Packages ApplicationPackages

/-- Recursive bodies retain both alternatives, including those never taken.
An elsif is a conditional in the false alternative. -/
inductive Block
  | empty
  | basic (head : Statements.Statement) (rest : Block)
  | conditional (arm : Control.Arm) (yes no rest : Block)
  | iteration (inner : ParseContext) (index : Nat) (header : Loops.Header) (body rest : Block)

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

  | .iteration inner index header body rest => do
    if !header.check ctx bodies flow index then none else
    let iteration ← body.check inner bodies (header.entry ctx flow index)
    let tail ← rest.check ctx bodies (header.exit ctx flow iteration.flow)
    return ⟨tail.flow, header.obligations ctx bodies flow ++ iteration.obligations ++ tail.obligations⟩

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

  | .iteration inner index header body rest => do
    let next ← header.run ctx env layout index (fun s => body.run inner env layout s) state
    rest.run ctx env layout next

/-- Every loop binder denotes local storage under the selected runtime layout.
These facts are derived from the original declaration and loop allocation. -/
def Block.LocalBinders (layout : FrameLayout) : Block → Prop
  | .empty => True
  | .basic _ rest => rest.LocalBinders layout
  | .conditional _ yes no rest => yes.LocalBinders layout ∧ no.LocalBinders layout ∧ rest.LocalBinders layout
  | .iteration _ index _ body rest =>
    (∃ identity, layout.integers index = .local identity) ∧ body.LocalBinders layout ∧ rest.LocalBinders layout

/-- The composition argument uses the original basic readings and the actual
guard outcomes. The native control walk must separately establish its token,
cursor and mask transitions; this relation does not assert that correspondence.
In particular both child bodies are required before their joined continuation. -/
inductive Walk (file : OriginalFile) (catalog : Visibility.Catalog) (bodies : Bodies) :
    (ctx : ParseContext) → ConditionGrammar file.prefixBytes → ApplicationScan → Block → ApplicationScan → Prop
  | empty {ctx lengths scan} : Walk file catalog bodies ctx lengths scan .empty scan
  | basic {ctx lengths before middle after head rest}
      (headRead : Statements.StepAt file ctx catalog bodies lengths before head middle)
      (tail : Walk file catalog bodies ctx lengths middle rest after) :
      Walk file catalog bodies ctx lengths before (.basic head rest) after
  | conditional {ctx lengths} {before testInput yesAfter noInput noAfter joined after : ApplicationScan}
      {arm : Control.Arm} {yes no rest : Block}
      (guard : Control.Original file ctx catalog (fun f => ctx.flow f) bodies testInput arm)
      (incoming : testInput.scan.facts = before.scan.facts)
      (positive : Walk file catalog bodies ctx lengths arm.thenInput yes yesAfter)
      (negative : Walk file catalog bodies ctx lengths noInput no noAfter)
      (falseInput : noInput.scan.facts = arm.condition.whenFalse)
      (join : ctx.flow joined.scan.facts = (ctx.flow yesAfter.scan.facts).join (ctx.flow noAfter.scan.facts))
      (tail : Walk file catalog bodies ctx lengths joined rest after) :
      Walk file catalog bodies ctx lengths before (.conditional arm yes no rest) after

  | iteration {ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest}
      (operands : Loops.Header.Operands file ctx header)
      (headerChecked : header.check ctx bodies (ctx.flow before.scan.facts) index = true)
      (analysis : inner.analysis = ctx.analysis.withIndex index header.bounds)
      (names : inner.names.shape = ctx.names.shape)
      (bodyReaders : Statements.ReaderFacts file inner catalog bodies innerLengths)
      (entered : inner.flow bodyInput.scan.facts = header.entry ctx (ctx.flow before.scan.facts) index)
      (inside : Walk file catalog bodies inner innerLengths bodyInput body bodyAfter)
      (exited : ctx.flow joined.scan.facts = header.exit ctx (ctx.flow before.scan.facts) (inner.flow bodyAfter.scan.facts))
      (tail : Walk file catalog bodies ctx lengths joined rest after) :
      Walk file catalog bodies ctx lengths before (.iteration inner index header body rest) after

abbrev Composition (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) := Walk file catalog bodies ctx lengths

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
    obtain ⟨rest, tailChecked, tailDischarged⟩ := ih readers
    refine ⟨first ++ rest, ?_, ?_⟩
    · simp [Block.check, headChecked, tailChecked]
    · rw [discharged_append, headDischarged, tailDischarged]; rfl
  | @conditional ctx lengths before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join tail ihYes ihNo ihTail =>
    obtain ⟨positiveChecks, positiveChecked, positiveDischarged⟩ := ihYes readers
    obtain ⟨negativeChecks, negativeChecked, negativeDischarged⟩ := ihNo readers
    obtain ⟨tailChecks, tailChecked, tailDischarged⟩ := ihTail readers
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

  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands headerChecked analysis names bodyReaders entered inside exited tail ihBody ihTail =>
    obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := ihBody bodyReaders
    obtain ⟨tailChecks, tailChecked, tailDischarged⟩ := ihTail readers
    rw [entered] at bodyChecked
    rw [exited] at tailChecked
    refine ⟨header.obligations ctx bodies (ctx.flow before.scan.facts) ++ bodyChecks ++ tailChecks, ?_, ?_⟩
    · simp only [Block.check, headerChecked, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (body.check inner bodies (header.entry ctx (ctx.flow before.scan.facts) index)).bind _ = _
      rw [bodyChecked]
      change (rest.check ctx bodies (header.exit ctx (ctx.flow before.scan.facts) (inner.flow bodyAfter.scan.facts))).bind _ = _
      rw [tailChecked]
      rfl
    · rw [discharged_append, discharged_append, header.discharged headerChecked, bodyDischarged, tailDischarged]
      rfl

/-- Structural preservation is proved separately from the body's totality. -/
theorem Composition.progress {file ctx catalog static lengths before code after}
    (source : Composition file ctx catalog static lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog static lengths)
    {env : Statements.Environment} {layout : FrameLayout} {state result : Statements.Runtime}
    (unique : layout.Injective) (ran : code.run ctx env layout state = some result) :
    Loops.Progress ctx.analysis layout state result := by
  induction source generalizing state result with
  | empty => cases ran; exact Loops.Progress.refl _ _ _
  | basic head _ ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (head.progress readers unique first).trans (ih readers rest)
  | conditional guard incoming positive negative falseInput join tail ihYes ihNo ihTail =>
    obtain ⟨truth, _, selected⟩ := Option.bind_eq_some_iff.mp ran
    cases truth with
    | false =>
      obtain ⟨next, branch, rest⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihNo readers branch).trans (ihTail readers rest)
    | true =>
      obtain ⟨next, branch, rest⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihYes readers branch).trans (ihTail readers rest)
  | iteration operands headerChecked analysis names bodyReaders entered inside exited tail ihBody ihTail =>
    obtain ⟨next, loopRun, restRun⟩ := Option.bind_eq_some_iff.mp ran
    have moved := Loops.Header.progress unique (fun a b bodyRun => analysis ▸ ihBody bodyReaders bodyRun) loopRun
    exact moved.trans (ihTail readers restRun)

/-- Every invocation follows only its selected branch, with the same input,
validity and rejection state used by the guard. Both branch checks remain in
`checked`; execution joins the selected exit before running the continuation. -/
theorem Composition.executed {file ctx catalog lengths before code after}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Composition file ctx catalog (env.functions.bodies reference) lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {state : Statements.Runtime}
    (fits : state.Fits ctx layout schema (ctx.flow before.scan.facts))
    (locals : code.LocalBinders layout) :
    ∃ out, code.run ctx env layout state = some out ∧ out.Fits ctx layout schema (ctx.flow after.scan.facts) := by
  induction source generalizing state with
  | empty => exact ⟨state, rfl, fits⟩
  | basic head _ ih =>
    obtain ⟨_, next, _, _, firstRun, nextFits⟩ := head.checked_run readers prefixValid valid frame fits
    obtain ⟨out, restRun, final⟩ := ih readers frame nextFits locals
    exact ⟨out, by simp [Block.run, firstRun, restRun], final⟩
  | @conditional ctx lengths before testInput yesAfter noInput noAfter joined after arm yes no rest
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
      obtain ⟨next, branchRun, nextFits⟩ := ihNo readers frame branchFit locals.2.1
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_right nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, restRun, final⟩ := ihTail readers frame joinedFit locals.2.2
      exact ⟨out, by simp [Block.run, evaluated, branchRun, restRun], final⟩
    | true =>
      have branchFit : state.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by
        rw [guard.checked.2.1]
        exact ⟨fits.globals, fits.declared, fits.strings, selected, fits.effects⟩
      obtain ⟨next, branchRun, nextFits⟩ := ihYes readers frame branchFit locals.1
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_left nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, restRun, final⟩ := ihTail readers frame joinedFit locals.2.2
      exact ⟨out, by simp [Block.run, evaluated, branchRun, restRun], final⟩

  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands headerChecked analysis names bodyReaders entered inside exited tail ihBody ihTail =>
    obtain ⟨identity, localIndex⟩ := locals.1
    have innerFrame : layout.Context schema inner.analysis := analysis.symm ▸ frame.withIndex localIndex header.bounds
    have bodySound (current : Statements.Runtime)
        (fit : current.Fits inner layout schema (header.entry ctx (ctx.flow before.scan.facts) index)) :
        ∃ result, body.run inner env layout current = some result ∧
          result.Fits inner layout schema (inner.flow bodyAfter.scan.facts) ∧
          Loops.Progress inner.analysis layout current result := by
      have inputFit : current.Fits inner layout schema (inner.flow bodyInput.scan.facts) := entered.symm ▸ fit
      obtain ⟨result, ran, final⟩ := ihBody bodyReaders innerFrame inputFit locals.2.1
      exact ⟨result, ran, final, Composition.progress inside bodyReaders frame.unique ran⟩
    obtain ⟨next, loopRun, nextFits, _⟩ := header.run_sound operands headerChecked prefixValid frame localIndex analysis names bodySound fits
    have joined : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := exited.symm ▸ nextFits
    obtain ⟨out, tailRun, final⟩ := ihTail readers frame joined locals.2.2
    exact ⟨out, by change (header.run ctx env layout index _ state).bind _ = _; rw [loopRun]; exact tailRun, final⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
