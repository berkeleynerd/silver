module

public import Silver.ScalarCallControlCondition
public import Silver.ScalarCallStatementProgress
public import Silver.ScalarCallLoopHeader
public import Silver.ScalarCallProcedureStatementSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
open Predicate Packages ApplicationPackages

/-- Recursive bodies retain both alternatives, including those never taken.
An elsif is a conditional in the false alternative. -/
inductive Block
  | empty
  | basic (head : Statements.Statement) (rest : Block)
  | procedure (call : ProcedureCall.Statement) (rest : Block)
  | conditional (arm : Control.Arm) (yes no rest : Block)
  | iteration (inner : ParseContext) (index : Nat) (header : Loops.Header) (body rest : Block)

def Block.check (ctx : ParseContext) (layout : FrameLayout) (bodies : Bodies) (flow : Flow) : Block → Option Statements.CheckResult
  | .empty => some ⟨flow, []⟩
  | .basic head rest => do
    let first ← head.check ctx bodies flow
    let tail ← rest.check ctx layout bodies first.flow
    return ⟨tail.flow, first.obligations ++ tail.obligations⟩
  | .procedure call rest => do
    let checks ← call.payload.check (callerAt ctx) bodies flow
    let tail ← rest.check ctx layout bodies (call.after ctx layout flow)
    return ⟨tail.flow, checks ++ tail.obligations⟩
  | .conditional arm yes no rest => do
    let flows ← arm.condition.original.value.term.analyze (callerAt ctx)
      (checkAt (expressionActualOps (callerAt ctx)) arm.condition.original.value.entries bodies) flow
    let positive ← yes.check ctx layout bodies (flows true)
    let negative ← no.check ctx layout bodies (flows false)
    let tail ← rest.check ctx layout bodies (positive.flow.join negative.flow)
    return ⟨tail.flow, arm.checks ctx bodies flow ++ positive.obligations ++ negative.obligations ++ tail.obligations⟩

  | .iteration inner index header body rest => do
    if !header.check ctx bodies flow index then none else
    let iteration ← body.check inner layout bodies (header.entry ctx flow index)
    let tail ← rest.check ctx layout bodies (header.exit ctx flow iteration.flow)
    return ⟨tail.flow, header.obligations ctx bodies flow ++ iteration.obligations ++ tail.obligations⟩

def Block.run (ctx : ParseContext) (env : Statements.Environment) (layout : FrameLayout)
    (state : Statements.Runtime) : Block → Option Statements.Runtime
  | .empty => some state
  | .basic head rest => do
    let next ← head.run ctx env layout state
    rest.run ctx env layout next
  | .procedure call rest => do
    let next ← call.run ctx env layout state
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
  | .basic _ rest | .procedure _ rest => rest.LocalBinders layout
  | .conditional _ yes no rest => yes.LocalBinders layout ∧ no.LocalBinders layout ∧ rest.LocalBinders layout
  | .iteration _ index _ body rest =>
    (∃ identity, layout.integers index = .local identity) ∧ body.LocalBinders layout ∧ rest.LocalBinders layout

/-- Each resolved call names a declaration in the reached runtime prefix.
This is metadata correspondence, separate from that prefix's universal safety. -/
def Block.CallsMatch (env : Statements.Environment) : Block → Prop
  | .empty => True
  | .basic _ rest => rest.CallsMatch env
  | .procedure call rest => call.Matches env ∧ rest.CallsMatch env
  | .conditional _ yes no rest => yes.CallsMatch env ∧ no.CallsMatch env ∧ rest.CallsMatch env
  | .iteration _ _ _ body rest => body.CallsMatch env ∧ rest.CallsMatch env

/-- Caller-owned observations retained across control-flow joins. The
callee's own runtime effects have a different field and never contribute
to these direct uses. -/
structure DirectFields where
  uses : Names.OperationSet
  queries : Bool
  callees : PackageBindings.RoutineSet

def directFields (s : ApplicationScan) : DirectFields :=
  ⟨s.scan.directUses, s.queriesValidity, s.directCallees⟩

def branchEffects (s : ApplicationScan) : Bool × DirectFields :=
  (s.scan.outputOnInvalid, directFields s)

def DirectFields.withReads (d : DirectFields) (e : ScalarReadEffects.ReadEffect) : DirectFields :=
  ⟨d.uses, d.queries || e.queriesValidity, PackageBindings.unionCallees d.callees e.directCallees⟩

def DirectFields.loop (d : DirectFields) (ctx : ParseContext) (catalog : Visibility.Catalog) :
    Loops.Header → DirectFields
  | .counted _ lower upper =>
    let effect := fun (v : CheckedInteger) => ReadEffects.complete ⟨ctx, catalog, none⟩
      (.integer v.original.value.term) v.original.value.entries
    d.withReads (ScalarReadEffects.unionReads (effect lower) (effect upper))
  | .range _ _ | .array _ _ => d

/-- The scanner visits both alternatives in source order. The tested
cursor supplies the original condition, even for a nested elsif. -/
structure ConditionalOutput (before tested yesInput yesAfter noInput noAfter result : ApplicationScan) : Prop where
  positive : yesInput.scan.outputOnInvalid = before.scan.outputOnInvalid
  negative : noInput.scan.outputOnInvalid = yesAfter.scan.outputOnInvalid
  joined : result.scan.outputOnInvalid = noAfter.scan.outputOnInvalid
  entry : directFields tested = directFields before
  alternative : directFields noInput = directFields yesAfter
  final : directFields result = directFields noAfter

theorem ConditionalOutput.ofBranches {before tested yesInput yesAfter noInput noAfter joined : ApplicationScan}
    (positive : yesInput.scan.outputOnInvalid = tested.scan.outputOnInvalid)
    (first : branchEffects tested = branchEffects before)
    (second : branchEffects noInput = branchEffects yesAfter)
    (last : branchEffects joined = branchEffects noAfter) :
    ConditionalOutput before tested yesInput yesAfter noInput noAfter joined :=
  ⟨positive.trans (congrArg Prod.fst first), congrArg Prod.fst second, congrArg Prod.fst last,
    congrArg Prod.snd first, congrArg Prod.snd second, congrArg Prod.snd last⟩

/-- Loop entry records both counted bounds. Exit keeps the observations
of the entire syntactically present body, even when the range is empty. -/
structure LoopOutput (ctx : ParseContext) (catalog : Visibility.Catalog) (header : Loops.Header)
    (before bodyInput bodyAfter joined : ApplicationScan) : Prop where
  entered : bodyInput.scan.outputOnInvalid = before.scan.outputOnInvalid
  exited : joined.scan.outputOnInvalid = bodyAfter.scan.outputOnInvalid
  inputs : directFields bodyInput = (directFields before).loop ctx catalog header
  final : directFields joined = directFields bodyAfter

/-- The composition argument uses the original basic readings and the actual
guard outcomes. The native control walk must separately establish its token,
cursor and mask transitions; this relation does not assert that correspondence.
In particular both child bodies are required before their joined continuation. -/
inductive Walk (file : OriginalFile) (catalog : Visibility.Catalog) (bodies : Bodies) (layout : FrameLayout) :
    (ctx : ParseContext) → ConditionGrammar file.prefixBytes → ApplicationScan → Block → ApplicationScan → Prop
  | empty {ctx lengths scan} : Walk file catalog bodies layout ctx lengths scan .empty scan
  | basic {ctx lengths before middle after head rest}
      (headRead : Statements.StepAt file ctx catalog bodies lengths before head middle)
      (tail : Walk file catalog bodies layout ctx lengths middle rest after) :
      Walk file catalog bodies layout ctx lengths before (.basic head rest) after
  | procedure {ctx lengths before middle after call rest}
      (headRead : ProcedureCall.At file ctx catalog bodies layout before call middle)
      (tail : Walk file catalog bodies layout ctx lengths middle rest after) :
      Walk file catalog bodies layout ctx lengths before (.procedure call rest) after
  | conditional {ctx lengths} {before testInput yesAfter noInput noAfter joined after : ApplicationScan}
      {arm : Control.Arm} {yes no rest : Block}
      (guard : Control.Original file ctx catalog (fun f => ctx.flow f) bodies testInput arm)
      (incoming : testInput.scan.facts = before.scan.facts)
      (positive : Walk file catalog bodies layout ctx lengths arm.thenInput yes yesAfter)
      (negative : Walk file catalog bodies layout ctx lengths noInput no noAfter)
      (falseInput : noInput.scan.facts = arm.condition.whenFalse)
      (join : ctx.flow joined.scan.facts = (ctx.flow yesAfter.scan.facts).join (ctx.flow noAfter.scan.facts))
      (output : ConditionalOutput before testInput arm.thenInput yesAfter noInput noAfter joined)
      (tail : Walk file catalog bodies layout ctx lengths joined rest after) :
      Walk file catalog bodies layout ctx lengths before (.conditional arm yes no rest) after

  | iteration {ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest}
      (operands : Loops.Header.Operands file ctx header)
      (headerChecked : header.check ctx bodies (ctx.flow before.scan.facts) index = true)
      (analysis : inner.analysis = ctx.analysis.withIndex index header.bounds)
      (names : inner.names.shape = ctx.names.shape)
      (bodyReaders : Statements.ReaderFacts file inner catalog bodies innerLengths)
      (entered : inner.flow bodyInput.scan.facts = header.entry ctx (ctx.flow before.scan.facts) index)
      (inside : Walk file catalog bodies layout inner innerLengths bodyInput body bodyAfter)
      (exited : ctx.flow joined.scan.facts = header.exit ctx (ctx.flow before.scan.facts) (inner.flow bodyAfter.scan.facts))
      (output : LoopOutput ctx catalog header before bodyInput bodyAfter joined)
      (tail : Walk file catalog bodies layout ctx lengths joined rest after) :
      Walk file catalog bodies layout ctx lengths before (.iteration inner index header body rest) after

abbrev Composition (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (bodies : Bodies) (layout : FrameLayout) (lengths : ConditionGrammar file.prefixBytes) := Walk file catalog bodies layout ctx lengths

/-- Check every branch on its own reached flow and concatenate all its
obligations before the continuation. This does not depend on running the guard
or on whether a body is reachable in a particular invocation. -/
theorem Composition.checked {file ctx catalog bodies layout lengths before code after}
    (source : Composition file ctx catalog bodies layout lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog bodies lengths) :
    ∃ checks, code.check ctx layout bodies (ctx.flow before.scan.facts) = some ⟨ctx.flow after.scan.facts, checks⟩ ∧
      discharged checks = true := by
  induction source with
  | empty => exact ⟨[], rfl, rfl⟩
  | basic head _ ih =>
    obtain ⟨first, headChecked, headDischarged⟩ := head.checked readers
    obtain ⟨rest, tailChecked, tailDischarged⟩ := ih readers
    refine ⟨first ++ rest, ?_, ?_⟩
    · simp [Block.check, headChecked, tailChecked]
    · rw [discharged_append, headDischarged, tailDischarged]; rfl
  | @procedure ctx lengths before middle after call code head tail ih =>
    obtain ⟨_, checked, discharged, flow⟩ := head.facts
    obtain ⟨rest, tailChecked, tailDischarged⟩ := ih readers
    rw [flow] at tailChecked
    refine ⟨call.payload.obligations (callerAt ctx) bodies (ctx.flow before.scan.facts) ++ rest, ?_, ?_⟩
    · simp [Block.check, checked, tailChecked]
    · rw [Predicate.discharged_append, discharged, tailDischarged]; rfl
  | @conditional ctx lengths before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join output tail ihYes ihNo ihTail =>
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
        let p ← yes.check ctx layout bodies (ctx.flow arm.condition.whenTrue)
        let n ← no.check ctx layout bodies (ctx.flow arm.condition.whenFalse)
        let t ← rest.check ctx layout bodies (p.flow.join n.flow)
        pure (⟨t.flow, arm.checks ctx bodies (ctx.flow before.scan.facts) ++ p.obligations ++ n.obligations ++ t.obligations⟩ : Statements.CheckResult)) = _
      rw [positiveChecked, negativeChecked]
      change (do
        let t ← rest.check ctx layout bodies ((ctx.flow yesAfter.scan.facts).join (ctx.flow noAfter.scan.facts))
        pure (⟨t.flow, _ ++ _ ++ _ ++ t.obligations⟩ : Statements.CheckResult)) = _
      rw [tailChecked]
      rfl
    · simp only [discharged_append, guardDischarged, positiveDischarged, negativeDischarged, tailDischarged, Bool.and_self]

  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands headerChecked analysis names bodyReaders entered inside exited output tail ihBody ihTail =>
    obtain ⟨bodyChecks, bodyChecked, bodyDischarged⟩ := ihBody bodyReaders
    obtain ⟨tailChecks, tailChecked, tailDischarged⟩ := ihTail readers
    rw [entered] at bodyChecked
    rw [exited] at tailChecked
    refine ⟨header.obligations ctx bodies (ctx.flow before.scan.facts) ++ bodyChecks ++ tailChecks, ?_, ?_⟩
    · simp only [Block.check, headerChecked, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      change (body.check inner layout bodies (header.entry ctx (ctx.flow before.scan.facts) index)).bind _ = _
      rw [bodyChecked]
      change (rest.check ctx layout bodies (header.exit ctx (ctx.flow before.scan.facts) (inner.flow bodyAfter.scan.facts))).bind _ = _
      rw [tailChecked]
      rfl
    · rw [discharged_append, discharged_append, header.discharged headerChecked, bodyDischarged, tailDischarged]
      rfl

/-- Structural preservation is proved separately from the body's totality. -/
theorem Composition.progress {file ctx catalog static layout lengths before code after}
    (source : Composition file ctx catalog static layout lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog static lengths)
    {env : Statements.Environment} {schema : StateSchema} {state result : Statements.Runtime}
    (frame : layout.Context schema ctx.analysis) (locals : code.LocalBinders layout)
    (ran : code.run ctx env layout state = some result) :
    Loops.Progress ctx.analysis layout state result := by
  induction source generalizing state result with
  | empty => cases ran; exact Loops.Progress.refl _ _ _
  | basic head _ ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (head.progress readers frame.unique first).trans (ih readers frame locals rest)
  | procedure head _ ih =>
    obtain ⟨next, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact (ProcedureCall.Statement.progress head.facts.2.1 frame first).trans
      (ih readers frame locals rest)
  | conditional guard incoming positive negative falseInput join output tail ihYes ihNo ihTail =>
    obtain ⟨truth, _, selected⟩ := Option.bind_eq_some_iff.mp ran
    cases truth with
    | false =>
      obtain ⟨next, branch, rest⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihNo readers frame locals.2.1 branch).trans (ihTail readers frame locals.2.2 rest)
    | true =>
      obtain ⟨next, branch, rest⟩ := Option.bind_eq_some_iff.mp selected
      exact (ihYes readers frame locals.1 branch).trans (ihTail readers frame locals.2.2 rest)
  | iteration operands headerChecked analysis names bodyReaders entered inside exited output tail ihBody ihTail =>
    obtain ⟨next, loopRun, restRun⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨identity, localIndex⟩ := locals.1
    have innerFrame : layout.Context schema _ := analysis.symm ▸ frame.withIndex localIndex _
    have moved := Loops.Header.progress frame.unique
      (fun a b bodyRun => analysis ▸ ihBody bodyReaders innerFrame locals.2.1 bodyRun) loopRun
    exact moved.trans (ihTail readers frame locals.2.2 restRun)

theorem Walk.outputMonotone {file ctx catalog bodies layout lengths before code after}
    (source : Composition file ctx catalog bodies layout lengths before code after)
    (quiet : after.scan.outputOnInvalid = false) : before.scan.outputOnInvalid = false := by
  induction source with
  | empty => exact quiet
  | basic head _ ih => exact head.outputMonotone (ih quiet)
  | procedure head _ ih =>
    exact (Bool.or_eq_false_iff.mp (head.outputOnInvalid.symm.trans (ih quiet))).1
  | conditional guard incoming positive negative falseInput join output tail ihYes ihNo ihTail =>
    have quietNo := output.joined.symm.trans (ihTail quiet)
    have quietYes := output.negative.symm.trans (ihNo quietNo)
    exact output.positive.symm.trans (ihYes quietYes)
  | iteration operands checked analysis names readers entered inside exited output tail ihBody ihTail =>
    exact output.entered.symm.trans (ihBody (output.exited.symm.trans (ihTail quiet)))

/-- Every invocation follows only its selected branch, with the same input,
validity and rejection state used by the guard. Both branch checks remain in
`checked`; execution joins the selected exit before running the continuation. -/
theorem Composition.executedWithEffects {file ctx catalog lengths before code after}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Composition file ctx catalog (env.functions.bodies reference) layout lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema)
    (matched : code.CallsMatch env) (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {state : Statements.Runtime}
    (fits : state.Fits ctx layout schema (ctx.flow before.scan.facts))
    (locals : code.LocalBinders layout) {possibleOutput : Bool}
    (bound : possibleOutput = false → after.scan.outputOnInvalid = false) :
    ∃ out, code.run ctx env layout state = some out ∧ out.Fits ctx layout schema (ctx.flow after.scan.facts) ∧
      Loops.Progress ctx.analysis layout state out possibleOutput := by
  induction source generalizing state with
  | empty => exact ⟨state, rfl, fits, Loops.Progress.refl _ _ _⟩
  | basic head tail ih =>
    obtain ⟨_, next, _, _, firstRun, nextFits⟩ := head.checked_run readers prefixValid valid frame fits
    obtain ⟨out, restRun, final, rest⟩ := ih readers matched frame nextFits locals bound
    have raw := head.progress readers frame.unique firstRun
    have extension := (head.effectExtension fits firstRun).weaken fun quiet => tail.outputMonotone (bound quiet)
    have step : Loops.Progress _ _ _ _ possibleOutput := ⟨raw.input, raw.inputValid, extension, raw.readonly⟩
    exact ⟨out, by simp [Block.run, firstRun, restRun], final, step.trans rest⟩
  | procedure head tail ih =>
    obtain ⟨arguments, checked, _, flow⟩ := head.facts
    obtain ⟨next, firstRun, nextFits, effect⟩ := ProcedureCall.Statement.executed
      arguments checked prefixValid callable matched.1 valid frame head.pathBounded fits
    rw [← flow] at nextFits
    obtain ⟨out, restRun, final, rest⟩ := ih readers matched.2 frame nextFits locals bound
    have raw := ProcedureCall.Statement.progress checked frame firstRun
    have extension := effect.weaken fun quiet =>
      (Bool.or_eq_false_iff.mp (head.outputOnInvalid.symm.trans (tail.outputMonotone (bound quiet)))).2
    have step : Loops.Progress _ _ _ _ possibleOutput := ⟨raw.input, raw.inputValid, extension, raw.readonly⟩
    exact ⟨out, by simp [Block.run, firstRun, restRun], final, step.trans rest⟩
  | @conditional ctx lengths before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join output tail ihYes ihNo ihTail =>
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
    have noBound (quiet : possibleOutput = false) := output.joined.symm.trans (tail.outputMonotone (bound quiet))
    have yesBound (quiet : possibleOutput = false) := output.negative.symm.trans (negative.outputMonotone (noBound quiet))
    cases truth with
    | false =>
      have branchFit : state.Fits ctx layout schema (ctx.flow noInput.scan.facts) := by
        rw [falseInput]
        exact ⟨fits.globals, fits.declared, fits.strings, selected, fits.effects⟩
      obtain ⟨next, branchRun, nextFits, branch⟩ := ihNo readers matched.2.1 frame branchFit locals.2.1 noBound
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_right nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, restRun, final, rest⟩ := ihTail readers matched.2.2 frame joinedFit locals.2.2 bound
      exact ⟨out, by simp [Block.run, evaluated, branchRun, restRun], final, branch.trans rest⟩
    | true =>
      have branchFit : state.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by
        rw [guard.checked.2.1]
        exact ⟨fits.globals, fits.declared, fits.strings, selected, fits.effects⟩
      obtain ⟨next, branchRun, nextFits, branch⟩ := ihYes readers matched.1 frame branchFit locals.1 yesBound
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_left nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, restRun, final, rest⟩ := ihTail readers matched.2.2 frame joinedFit locals.2.2 bound
      exact ⟨out, by simp [Block.run, evaluated, branchRun, restRun], final, branch.trans rest⟩

  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands headerChecked analysis names bodyReaders entered inside exited output tail ihBody ihTail =>
    obtain ⟨identity, localIndex⟩ := locals.1
    have innerFrame : layout.Context schema inner.analysis := analysis.symm ▸ frame.withIndex localIndex header.bounds
    have bodySound (current : Statements.Runtime)
        (fit : current.Fits inner layout schema (header.entry ctx (ctx.flow before.scan.facts) index)) :
        ∃ result, body.run inner env layout current = some result ∧
          result.Fits inner layout schema (inner.flow bodyAfter.scan.facts) ∧
          Loops.Progress inner.analysis layout current result possibleOutput := by
      have inputFit : current.Fits inner layout schema (inner.flow bodyInput.scan.facts) := entered.symm ▸ fit
      exact ihBody bodyReaders matched.1 innerFrame inputFit locals.2.1
        (fun quiet => output.exited.symm.trans (tail.outputMonotone (bound quiet)))
    obtain ⟨next, loopRun, nextFits, loopProgress⟩ := header.run_sound operands headerChecked prefixValid frame localIndex analysis names bodySound fits
    have joined : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := exited.symm ▸ nextFits
    obtain ⟨out, tailRun, final, rest⟩ := ihTail readers matched.2 frame joined locals.2.2 bound
    exact ⟨out, by change (header.run ctx env layout index _ state).bind _ = _; rw [loopRun]; exact tailRun,
      final, loopProgress.trans rest⟩

theorem Composition.executed {file ctx catalog lengths before code after}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Composition file ctx catalog (env.functions.bodies reference) layout lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema)
    (matched : code.CallsMatch env) (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {state : Statements.Runtime}
    (fits : state.Fits ctx layout schema (ctx.flow before.scan.facts))
    (locals : code.LocalBinders layout) :
    ∃ out, code.run ctx env layout state = some out ∧ out.Fits ctx layout schema (ctx.flow after.scan.facts) := by
  obtain ⟨out, ran, fit, _⟩ := source.executedWithEffects readers prefixValid callable matched valid frame fits locals
    (possibleOutput := after.scan.outputOnInvalid) (fun quiet => quiet)
  exact ⟨out, ran, fit⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks
