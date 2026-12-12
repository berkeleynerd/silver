module

public import Silver.ProtectedControlComposition
public import Silver.ScalarCallConditionalLocality

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks.Full
open Predicate Packages ApplicationPackages Statements

private theorem selectedFits {file ctx catalog scan arm}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Control.Original file ctx catalog (fun f => ctx.flow f) (env.functions.bodies reference) scan arm)
    (prefixValid : env.functions.Valid schema) {state : Runtime}
    (fits : state.Fits ctx layout schema (ctx.flow scan.scan.facts)) :
    ∃ truth, arm.choose ctx (env.functions.bodies state.shared.globals) (state.state layout) = some truth ∧
      state.Fits ctx layout schema (ctx.flow (outcome arm.condition.result truth)) := by
  have permission : (callerAt ctx).Allows (ctx.flow scan.scan.facts) (state.state layout) :=
    ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
  obtain ⟨truth, evaluated, selected⟩ := source.selectedFlow
    (env.functions.bodies_declarations reference state.shared.globals)
    (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready prefixValid).sound fits.globals hit _) permission fits.allowed
  exact ⟨truth, evaluated, fits.globals, fits.declared, fits.strings, selected, fits.effects⟩

/-- Equal captured inputs select the same branches, including nested calls in
the guard. Each selected child preserves the package frame relation, and the
joined continuation receives the actually reached runtime state. -/
theorem Composition.run_agrees {file ctx catalog lengths before code after cells}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Composition file ctx catalog (env.functions.bodies reference) layout lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema)
    (matched : code.CallsMatch env)
    (valid : schema.Valid) (frame : layout.Context schema ctx.analysis) (locals : code.LocalBinders layout)
    (shape : code.PackageShape) (covered : (code.footprint layout env.functions).CapturedIn cells)
    {left right : Runtime} (same : Runtime.Agrees cells left right)
    (leftFits : left.Fits ctx layout schema (ctx.flow before.scan.facts))
    (rightFits : right.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ first second, code.run ctx env layout left = some first ∧ code.run ctx env layout right = some second ∧
      first.Fits ctx layout schema (ctx.flow after.scan.facts) ∧
      second.Fits ctx layout schema (ctx.flow after.scan.facts) ∧ first.Agrees cells second := by
  induction source generalizing left right with
  | empty => exact ⟨left, right, rfl, rfl, leftFits, rightFits, same⟩
  | basic head _ ih =>
    obtain ⟨_, a, _, _, arun, afit⟩ := head.checked_run readers prefixValid valid frame leftFits
    obtain ⟨_, b, _, _, brun, bfit⟩ := head.checked_run readers prefixValid valid frame rightFits
    have next := Statements.Statement.run_agrees same prefixValid leftFits.globals rightFits.globals
      shape.1 covered.left arun brun
    obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ih readers matched frame locals shape.2 covered.right next afit bfit
    exact ⟨first, second, by simp [Block.run, arun, lrun], by simp [Block.run, brun, rrun], lf, rf, final⟩
  | @procedure ctx lengths before middle after call code head tail ih =>
    obtain ⟨arguments, checked, _, flow⟩ := head.facts
    obtain ⟨a, arun, af, _⟩ := call.executed arguments checked prefixValid callable matched.1 valid frame head.pathBounded leftFits
    obtain ⟨b, brun, bf, _⟩ := call.executed arguments checked prefixValid callable matched.1 valid frame head.pathBounded rightFits
    have ab := call.run_agrees same prefixValid leftFits.globals rightFits.globals callable.packageProcedures matched.1
      shape.1 covered.left arun brun
    rw [← flow] at af bf
    obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ih readers matched.2 frame locals shape.2 covered.right ab af bf
    exact ⟨first, second, by simp [Block.run, arun, lrun], by simp [Block.run, brun, rrun], lf, rf, final⟩
  | getter head _ sourceBodies _ ih =>
    obtain ⟨a, arun, afit, _⟩ := head.executed sourceBodies prefixValid valid frame leftFits
    obtain ⟨b, brun, bfit, _⟩ := head.executed sourceBodies prefixValid valid frame rightFits
    have next := Statements.Statement.run_agrees same prefixValid leftFits.globals rightFits.globals
      shape.1 covered.left arun brun
    obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ih readers matched frame locals shape.2 covered.right next afit bfit
    exact ⟨first, second, by simp [Block.run, arun, lrun], by simp [Block.run, brun, rrun], lf, rf, final⟩
  | acquiring head _ sourceBodies addresses _ ih =>
    obtain ⟨a, arun, afit, _⟩ := head.executed addresses sourceBodies matched.1 prefixValid callable valid frame leftFits
    obtain ⟨b, brun, bfit, _⟩ := head.executed addresses sourceBodies matched.1 prefixValid callable valid frame rightFits
    have next := ProcedureCall.Statement.run_agrees same prefixValid leftFits.globals rightFits.globals
      callable.packageProcedures matched.1 shape.1 covered.left arun brun
    obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ih readers matched.2 frame locals shape.2 covered.right next afit bfit
    exact ⟨first, second, by simp [Block.run, arun, lrun], by simp [Block.run, brun, rrun], lf, rf, final⟩
  | @conditional ctx lengths before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join output tail ihYes ihNo ihTail =>
    have firstFit : left.Fits ctx layout schema (ctx.flow testInput.scan.facts) := incoming.symm ▸ leftFits
    have secondFit : right.Fits ctx layout schema (ctx.flow testInput.scan.facts) := incoming.symm ▸ rightFits
    obtain ⟨a, arun, afit⟩ := selectedFits guard prefixValid firstFit
    obtain ⟨b, brun, bfit⟩ := selectedFits guard prefixValid secondFit
    have agrees := guard_agrees same ctx layout prefixValid leftFits.globals rightFits.globals shape.1 covered.left
    rw [arun, brun] at agrees
    have equal : b = a := Option.some.inj agrees
    subst b
    cases a with
    | false =>
      have af : left.Fits ctx layout schema (ctx.flow noInput.scan.facts) := by rw [falseInput]; exact afit
      have bf : right.Fits ctx layout schema (ctx.flow noInput.scan.facts) := by rw [falseInput]; exact bfit
      obtain ⟨x, y, xrun, yrun, xf, yf, xy⟩ := ihNo readers matched.2.1 frame locals.2.1 shape.2.2.1 covered.right.left.right same af bf
      have xJoined : x.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨xf.globals, xf.declared, xf.strings, Flow.join_right xf.allowed, xf.effects⟩
      have yJoined : y.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨yf.globals, yf.declared, yf.strings, Flow.join_right yf.allowed, yf.effects⟩
      obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ihTail readers matched.2.2 frame locals.2.2 shape.2.2.2 covered.right.right xy xJoined yJoined
      exact ⟨first, second, by simp [Block.run, arun, xrun, lrun], by simp [Block.run, brun, yrun, rrun], lf, rf, final⟩
    | true =>
      have af : left.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by rw [guard.checked.2.1]; exact afit
      have bf : right.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by rw [guard.checked.2.1]; exact bfit
      obtain ⟨x, y, xrun, yrun, xf, yf, xy⟩ := ihYes readers matched.1 frame locals.1 shape.2.1 covered.right.left.left same af bf
      have xJoined : x.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨xf.globals, xf.declared, xf.strings, Flow.join_left xf.allowed, xf.effects⟩
      have yJoined : y.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]; exact ⟨yf.globals, yf.declared, yf.strings, Flow.join_left yf.allowed, yf.effects⟩
      obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ihTail readers matched.2.2 frame locals.2.2 shape.2.2.2 covered.right.right xy xJoined yJoined
      exact ⟨first, second, by simp [Block.run, arun, xrun, lrun], by simp [Block.run, brun, yrun, rrun], lf, rf, final⟩

  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands headerChecked analysis names bodyReaders entered inside exited output tail ihBody ihTail =>
    obtain ⟨identity, localIndex⟩ := locals.1
    have innerFrame : layout.Context schema inner.analysis := analysis.symm ▸ frame.withIndex localIndex header.bounds
    have bodySound (st : Runtime) (fit : st.Fits inner layout schema (header.entry ctx (ctx.flow before.scan.facts) index)) :
        ∃ result, body.run inner env layout st = some result ∧ result.Fits inner layout schema (inner.flow bodyAfter.scan.facts) ∧
          Loops.Progress inner.analysis layout st result := by
      obtain ⟨result, ran, out⟩ := Composition.executed inside bodyReaders prefixValid callable matched.1 valid innerFrame
        (entered.symm ▸ fit) locals.2.1
      exact ⟨result, ran, out, Composition.progress inside bodyReaders innerFrame locals.2.1 ran⟩
    obtain ⟨a, arun, af, _⟩ := header.run_sound operands headerChecked prefixValid frame localIndex analysis names bodySound leftFits
    obtain ⟨b, brun, bf, _⟩ := header.run_sound operands headerChecked prefixValid frame localIndex analysis names bodySound rightFits
    have ab := header.run_agrees operands headerChecked prefixValid frame localIndex analysis names shape.1
      (fun c h => covered.left c (Or.inl h)) bodySound (by
        intro l r x y agree fl fr xl yr
        obtain ⟨x', y', xrun, yrun, _, _, results⟩ := ihBody bodyReaders matched.1 innerFrame locals.2.1 shape.2.1
          covered.right.left agree (entered.symm ▸ fl) (entered.symm ▸ fr)
        exact (Option.some.inj (xrun.symm.trans xl)) ▸ (Option.some.inj (yrun.symm.trans yr)) ▸ results)
      same leftFits rightFits arun brun
    obtain ⟨first, second, lrun, rrun, lf, rf, final⟩ := ihTail readers matched.2 frame locals.2.2 shape.2.2
      covered.right.right ab (exited.symm ▸ af) (exited.symm ▸ bf)
    exact ⟨first, second, by change (header.run ctx env layout index _ left).bind _ = _; rw [arun]; exact lrun,
      by change (header.run ctx env layout index _ right).bind _ = _; rw [brun]; exact rrun, lf, rf, final⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlBlocks.Full
