module

public import Silver.ProtectedEnvironmentOrder

@[expose] public section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open Predicate ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ControlBlocks ApplicationPackages

/-- Recover an ordered sequence of immediate library calls from the same
source walk and incoming frame used by the checked evaluator. Static edges
are required for both arms and the loop body, including unexecuted syntax. -/
theorem traversal {file ctx catalog lengths before code after info caller}
    {env : Statements.Environment} {reference : Frame} {layout : FrameLayout} {schema : StateSchema}
    (source : Full.Composition file ctx catalog (env.functions.bodies reference) layout lengths before code after)
    (readers : Statements.ReaderFacts file ctx catalog (env.functions.bodies reference) lengths)
    (prefixValid : env.functions.Valid schema) (callable : ProcedureCall.Callable env schema)
    (matched : code.CallsMatch env) (valid : schema.Valid)
    (frame : layout.Context schema ctx.analysis) {state : Statements.Runtime}
    (fits : state.Fits ctx layout schema (ctx.flow before.scan.facts))
    (locals : code.LocalBinders layout) (edges : Locking.BlockEdges info caller code) :
    ∃ out events, Order file catalog env layout schema info caller code ctx state out events ∧
      out.Fits ctx layout schema (ctx.flow after.scan.facts) := by
  induction source generalizing state with
  | empty => exact ⟨state, [], by rw [Order]; exact ⟨rfl, rfl⟩, fits⟩
  | basic head _ ih =>
    obtain ⟨_, next, _, _, ran, nextFits⟩ := head.checked_run readers prefixValid valid frame fits
    obtain ⟨first, visited⟩ := basic_at head fits.globals edges.1 ran
    obtain ⟨out, events, later, final⟩ := ih readers matched frame nextFits locals edges.2
    refine ⟨out, first ++ events, ?_, final⟩
    rw [Order]
    exact ⟨_, first, events, visited, later, rfl⟩
  | procedure head _ ih =>
    obtain ⟨arguments, checked, _, flow⟩ := head.facts
    obtain ⟨next, ran, nextFits, _⟩ := ProcedureCall.Statement.executed
      arguments checked prefixValid callable matched.1 valid frame head.pathBounded fits
    obtain ⟨first, visited⟩ := procedure_at arguments checked prefixValid matched.1 head.pathBounded fits ran
    rw [← flow] at nextFits
    obtain ⟨out, events, later, final⟩ := ih readers matched.2 frame nextFits locals edges.2
    refine ⟨out, first ++ events, ?_, final⟩
    rw [Order]
    exact ⟨_, _, _, visited, edges.1, ran, later, rfl⟩
  | getter head scope same _ ih =>
    obtain ⟨next, ran, nextFits, _⟩ := head.executed same prefixValid valid frame fits
    obtain ⟨first, visited⟩ := getter_at (.selected head scope) fits.globals edges.1 ran
    obtain ⟨out, events, later, final⟩ := ih readers matched frame nextFits locals edges.2
    refine ⟨out, first ++ events, ?_, final⟩
    rw [Order]
    exact ⟨_, _, _, visited, later, rfl⟩
  | acquiring head _ same addresses _ ih =>
    obtain ⟨next, ran, nextFits, _⟩ := head.executed addresses same matched.1 prefixValid callable valid frame fits
    obtain ⟨arguments, checked, _, _⟩ := head.facts
    rw [same] at checked
    obtain ⟨first, visited⟩ := procedure_at arguments checked prefixValid matched.1 head.context.within fits ran
    obtain ⟨out, events, later, final⟩ := ih readers matched.2 frame nextFits locals edges.2
    refine ⟨out, first ++ events, ?_, final⟩
    rw [Order]
    exact ⟨_, _, _, visited, edges.1, ran, later, rfl⟩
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
    cases truth with
    | false =>
      have branchFit : state.Fits ctx layout schema (ctx.flow noInput.scan.facts) := by
        rw [falseInput]
        exact ⟨fits.globals, fits.declared, fits.strings, selected, fits.effects⟩
      obtain ⟨next, first, branch, nextFits⟩ := ihNo readers matched.2.1 frame branchFit locals.2.1 edges.2.1
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_right nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, back, later, final⟩ := ihTail readers matched.2.2 frame joinedFit locals.2.2 edges.2.2
      refine ⟨out, first ++ back, ?_, final⟩
      rw [Order]
      exact ⟨false, next, first, back, evaluated, branch, later, rfl⟩
    | true =>
      have branchFit : state.Fits ctx layout schema (ctx.flow arm.thenInput.scan.facts) := by
        rw [guard.checked.2.1]
        exact ⟨fits.globals, fits.declared, fits.strings, selected, fits.effects⟩
      obtain ⟨next, first, branch, nextFits⟩ := ihYes readers matched.1 frame branchFit locals.1 edges.1
      have joinedFit : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := by
        rw [join]
        exact ⟨nextFits.globals, nextFits.declared, nextFits.strings, Flow.join_left nextFits.allowed, nextFits.effects⟩
      obtain ⟨out, back, later, final⟩ := ihTail readers matched.2.2 frame joinedFit locals.2.2 edges.2.2
      refine ⟨out, first ++ back, ?_, final⟩
      rw [Order]
      exact ⟨true, next, first, back, evaluated, branch, later, rfl⟩
  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands headerChecked analysis names bodyReaders entered inside exited output tail ihBody ihTail =>
    obtain ⟨identity, localIndex⟩ := locals.1
    have innerFrame : layout.Context schema inner.analysis := analysis.symm ▸ frame.withIndex localIndex header.bounds
    have bodySound (current : Statements.Runtime)
        (fit : current.Fits inner layout schema (header.entry ctx (ctx.flow before.scan.facts) index)) :
        ∃ result, body.run inner env layout current = some result ∧
          result.Fits inner layout schema (inner.flow bodyAfter.scan.facts) ∧
          Loops.Progress inner.analysis layout current result := by
      have inputFit : current.Fits inner layout schema (inner.flow bodyInput.scan.facts) := entered.symm ▸ fit
      obtain ⟨out, ran, final⟩ :=
        Full.Composition.executed inside bodyReaders prefixValid callable matched.1 valid innerFrame inputFit locals.2.1
      exact ⟨_, ran, final, Full.Composition.progress inside bodyReaders innerFrame locals.2.1 ran⟩
    have observed (current : Statements.Runtime)
        (fit : current.Fits inner layout schema (header.entry ctx (ctx.flow before.scan.facts) index))
        (result) (ran : body.run inner env layout current = some result) :
        ∃ events, Order file catalog env layout schema info caller body inner current result events := by
      have inputFit : current.Fits inner layout schema (inner.flow bodyInput.scan.facts) := entered.symm ▸ fit
      obtain ⟨_, events, visited, _⟩ := ihBody bodyReaders matched.1 innerFrame inputFit locals.2.1 edges.1
      exact ⟨events, Option.some.inj (visited.execution.symm.trans ran) ▸ visited⟩
    obtain ⟨next, first, visits, nextFits⟩ := header.visits (body := fun s => body.run inner env layout s)
      (traced := Order file catalog env layout schema info caller body inner)
      operands headerChecked prefixValid frame localIndex analysis names bodySound observed fits
    have joined : next.Fits ctx layout schema (ctx.flow joined.scan.facts) := exited.symm ▸ nextFits
    obtain ⟨out, back, later, final⟩ := ihTail readers matched.2 frame joined locals.2.2 edges.2
    refine ⟨out, first ++ back, ?_, final⟩
    rw [Order]
    exact ⟨next, first, back, visits, later, rfl⟩

end Silver.Packages.ProtectedObjects.EnvironmentTrace
