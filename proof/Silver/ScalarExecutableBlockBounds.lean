module

public import Silver.ScalarExecutableBoundsRun

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Predicate Packages Initializers ApplicationPackages ControlBlocks
open Statements (Environment Runtime)

/-- The invocation's callable declarations and unchanged process input. -/
structure Invocation (env : Statements.Environment) (schema : StateSchema) (input : Source) : Prop where
  functions : env.functions.Valid schema
  callable : ProcedureCall.Callable env schema
  schemaValid : schema.Valid
  printable : Bindings.Printable input
  capacity : input.length ≤ maxSourceLength

/-- Loop entry changes the Integer layout and retains the same constrained
text objects. The bytes supplied here are the current executable values. -/
structure TextLayout (ctx : ParseContext) (layout : FrameLayout) (schema : StateSchema) (allocated : TextStore) (input : Source) : Prop where
  frame : layout.Context schema ctx.analysis
  texts : ∀ state : State, state.input = input → Bindings.Fits ctx.names.shape state.input state.values →
    HeaderTextFrame ctx.names (allocated.withValues state.values) state

private theorem TextLayout.runtime {ctx layout schema allocated input env reference state flow}
    (frame : TextLayout ctx layout schema allocated input) (call : Invocation env schema input)
    (fit : Runtime.Fits state ctx layout schema flow) (same : state.input = input) :
    TextRuntime ctx (env.functions.bodies reference) (env.functions.bodies state.shared.globals)
      (allocated.withValues state.values) (state.state layout) := by
  have sameInput : (state.state layout).input = input := same
  exact ⟨frame.texts (state.state layout) same fit.strings, sameInput.symm ▸ call.printable, sameInput.symm ▸ call.capacity,
    env.functions.bodies_declarations reference state.shared.globals, fun _ _ found _ =>
      (ExpressionFunctions.Prefix.ready call.functions).sound fit.globals found _⟩

private theorem allowed {ctx layout schema state flow} (fit : Runtime.Fits state ctx layout schema flow) :
    (callerAt ctx).Allows flow (state.state layout) :=
  ⟨trivial, fit.strings, state.effects.contains .reject, fit.allowed⟩

/-- Check every executed String operand of the original body on its reached
state. Each loop entry evaluates its captured bounds once and carries the
actual bytes, declaration endpoints and process input through the fold. -/
theorem blockBounds {file ctx catalog lengths before code after}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema} {allocated input}
    (source : Composition file ctx catalog (env.functions.bodies reference) layout lengths before code after)
    (sites : BlockSites file ctx code)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (call : Invocation env schema input) (frame : TextLayout ctx layout schema allocated input)
    (matched : code.CallsMatch env) (locals : code.LocalBinders layout) {state : Runtime} (same : state.input = input)
    (fit : state.Fits ctx layout schema (ctx.flow before.scan.facts)) :
    ∃ out, run (env.functions.bodies reference) allocated ctx env layout state code = some out ∧
      out.Fits ctx layout schema (ctx.flow after.scan.facts) := by
  induction source generalizing state with
  | empty => exact ⟨state, rfl, fit⟩
  | basic head _ tail =>
    have bound := statementBounds sites.1 head readers (frame.runtime call fit same) (allowed fit)
    obtain ⟨_, next, _, _, first, nextFits⟩ := head.checked_run readers call.functions call.schemaValid frame.frame fit
    have unchanged := (head.progress readers frame.frame.unique first).input.trans same
    obtain ⟨result, rest, final⟩ := tail sites.2 readers frame matched locals unchanged nextFits
    exact ⟨result, (requireBounds_eq bound _).trans (Option.bind_eq_some_iff.mpr ⟨next, first, rest⟩), final⟩
  | procedure head _ tail =>
    have bound := procedureBounds head sites.1 (frame.runtime call fit same) (allowed fit)
    obtain ⟨arguments, checked, _, flow⟩ := head.facts
    obtain ⟨next, first, nextFits, _⟩ := ProcedureCall.Statement.executed arguments checked call.functions call.callable matched.1
      call.schemaValid frame.frame head.pathBounded fit
    have unchanged := (ProcedureCall.Statement.progress checked frame.frame first).input.trans same
    rw [← flow] at nextFits
    obtain ⟨result, rest, final⟩ := tail sites.2 readers frame matched.2 locals unchanged nextFits
    exact ⟨result, (requireBounds_eq bound _).trans (Option.bind_eq_some_iff.mpr ⟨next, first, rest⟩), final⟩
  | @conditional ctx lengths before testInput yesAfter noInput noAfter joined after arm yes no rest
      guard incoming positive negative falseInput join output tail ihYes ihNo ihTail =>
    have perm : (callerAt ctx).Allows (ctx.flow testInput.scan.facts) (state.state layout) := incoming.symm ▸ allowed fit
    have bound := guardBounds guard sites.1 (frame.runtime call fit same) perm
    have branches := guard.selectedFlow (env.functions.bodies_declarations reference state.shared.globals)
      (fun _ _ hit _ => (ExpressionFunctions.Prefix.ready call.functions).sound fit.globals hit _) perm (incoming.symm ▸ fit.allowed)
    obtain ⟨truth, chose, branch⟩ := branches
    cases truth with
    | false =>
      have branchFit : state.Fits ctx layout schema (ctx.flow noInput.scan.facts) :=
        ⟨fit.globals, fit.declared, fit.strings, falseInput.symm ▸ branch, fit.effects⟩
      obtain ⟨next, ran, fitted⟩ := ihNo sites.2.2.1 readers frame matched.2.1 locals.2.1 same branchFit
      have middle := (Composition.progress negative readers frame.frame locals.2.1 (run_original ran)).input.trans same
      have joinFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) :=
        ⟨fitted.globals, fitted.declared, fitted.strings, join.symm ▸ Flow.join_right fitted.allowed, fitted.effects⟩
      obtain ⟨out, afterRun, final⟩ := ihTail sites.2.2.2 readers frame matched.2.2 locals.2.2 middle joinFit
      exact ⟨out, (requireBounds_eq bound _).trans
        (Option.bind_eq_some_iff.mpr ⟨false, chose, Option.bind_eq_some_iff.mpr ⟨next, ran, afterRun⟩⟩), final⟩
    | true =>
      have branchFit : state.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) :=
        ⟨fit.globals, fit.declared, fit.strings, guard.checked.2.1.symm ▸ branch, fit.effects⟩
      obtain ⟨next, ran, fitted⟩ := ihYes sites.2.1 readers frame matched.1 locals.1 same branchFit
      have middle := (Composition.progress positive readers frame.frame locals.1 (run_original ran)).input.trans same
      have joinFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) :=
        ⟨fitted.globals, fitted.declared, fitted.strings, join.symm ▸ Flow.join_left fitted.allowed, fitted.effects⟩
      obtain ⟨out, afterRun, final⟩ := ihTail sites.2.2.2 readers frame matched.2.2 locals.2.2 middle joinFit
      exact ⟨out, (requireBounds_eq bound _).trans
        (Option.bind_eq_some_iff.mpr ⟨true, chose, Option.bind_eq_some_iff.mpr ⟨next, ran, afterRun⟩⟩), final⟩
  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands checked analysis names bodyReaders entered inside exited output tail ihBody ihTail =>
    have bound := loopBounds operands sites.2.1 (frame.runtime (reference := reference) call fit same)
    obtain ⟨identity, localIndex⟩ := locals.1
    have innerFrame : TextLayout inner layout schema allocated input :=
      ⟨analysis.symm ▸ frame.frame.withIndex localIndex header.bounds,
        fun s h values => sites.1.1.symm ▸ frame.texts s h (sites.1.1 ▸ values)⟩
    let audited := fun current => run (env.functions.bodies reference) allocated inner env layout current body
    let step := fun current : Runtime => if current.input = input then audited current else body.run inner env layout current
    have executeBody (current : Runtime) (fitted : current.Fits inner layout schema (header.entry ctx (ctx.flow before.scan.facts) index)) :
        ∃ result, step current = some result ∧ result.Fits inner layout schema (inner.flow bodyAfter.scan.facts) ∧
          Loops.Progress inner.analysis layout current result := by
      have entryFit : current.Fits inner layout schema (inner.flow bodyInput.scan.facts) := entered.symm ▸ fitted
      by_cases active : current.input = input
      · obtain ⟨result, ran, final⟩ := ihBody sites.2.2.1 bodyReaders innerFrame matched.1 locals.2.1 active entryFit
        exact ⟨result, (ite_eq_left active).trans ran, final, Composition.progress inside bodyReaders innerFrame.frame locals.2.1 (run_original ran)⟩
      · obtain ⟨result, ran, final⟩ := Composition.executed inside bodyReaders call.functions call.callable matched.1 call.schemaValid
          innerFrame.frame entryFit locals.2.1
        exact ⟨result, (ite_eq_right active).trans ran, final, Composition.progress inside bodyReaders innerFrame.frame locals.2.1 ran⟩
    obtain ⟨next, loop, nextFit, progress⟩ := header.run_sound operands checked call.functions frame.frame localIndex analysis names executeBody fit
    have replayed := headerReplay (one := step) (two := audited) (held := fun bytes => bytes = input) header
      (fun current result active one => by
        have ran : audited current = some result := (ite_eq_left active).symm.trans one
        exact ⟨ran, (Composition.progress inside bodyReaders innerFrame.frame locals.2.1 (run_original ran)).input.trans active⟩) same loop
    obtain ⟨out, afterRun, final⟩ := ihTail sites.2.2.2 readers frame matched.2 locals.2.2 replayed.2 (exited.symm ▸ nextFit)
    exact ⟨out, (requireBounds_eq bound _).trans (Option.bind_eq_some_iff.mpr ⟨next, replayed.1, afterRun⟩), final⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Executable
