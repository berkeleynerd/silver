module

public import Silver.ProtectedEnvironmentCalls
public import Silver.ProtectedEnvironmentLoops

@[expose] public section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open Compose Predicate PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ExpressionFunctions ControlBlocks

/-- Invert the successful whole-call operand, retaining the actual result
before the destination write. Checking the Integer range cannot change it. -/
theorem output_value {file position kind} {call : WrittenCall ReadExpression} {evaluate state value}
    (ran : (call.materialize file position kind).term.evaluate evaluate state = some value) :
    evaluate state (call.entry file position kind ReadExpression.term).key = some value := by
  cases kind with
  | integer =>
    let key := (call.entry file position .integer ReadExpression.term).key
    change ((IntegerOperand.call key).evaluate evaluate state).map Value.integer = some value at ran
    obtain ⟨n, evaluated, rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [IntegerOperand.evaluate, ite_eq_right (fun h => h (show key.kind = .integer from rfl))] at evaluated
    obtain ⟨v, root, checked⟩ := Option.bind_eq_some_iff.mp evaluated
    cases v with
    | integer m =>
      change Integer.checkedValue m = some n at checked
      unfold Integer.checkedValue at checked
      split at checked
      · cases checked
        exact root
      · contradiction
    | boolean | array => contradiction
  | boolean =>
    let key := (call.entry file position .boolean ReadExpression.term).key
    change ((BooleanOperand.call key).evaluate evaluate state).map Value.boolean = some value at ran
    obtain ⟨b, evaluated, rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [BooleanOperand.evaluate, ite_eq_right (fun h => h (show key.kind = .boolean from rfl))] at evaluated
    obtain ⟨v, root, checked⟩ := Option.bind_eq_some_iff.mp evaluated
    cases v with
    | boolean flag =>
      change some flag = some b at checked
      cases checked
      exact root
    | integer | array => contradiction

/-- Recognition concerns the actual decoded statement and its context.
A second parse at another cursor cannot turn a selected getter into a
silent assignment, even when the two assignments have the same target. -/
inductive GetterHead (file : OriginalFile) (catalog : Visibility.Catalog) :
    ParseContext → Statements.Statement → Prop
  | selected {site : BasicStatement.Site file} {call}
      (read : ApplicationBasic.GetterReading site call) (scope : site.catalog = catalog) :
      GetterHead file catalog site.ctx.model (ApplicationBasic.getterStatement site call)

/-- Ordinary leaves use their ordinary reader. A whole-call assignment
carries the original protected key and its actual evaluated vector. -/
inductive BasicAt (file : OriginalFile) (catalog : Visibility.Catalog) (env : Statements.Environment)
    (layout : FrameLayout) (schema : StateSchema) (info : Metadata) (caller : Locking.Caller)
    (state : Statements.Runtime) : ParseContext → Statements.Statement → Statements.Runtime → List Visit → Prop
  | ordinary {ctx item before after out reference lengths}
      (source : Statements.StepAt file ctx catalog (env.functions.bodies reference) lengths before item after)
      (absent : ¬ GetterHead file catalog ctx item)
      (ran : item.run ctx env layout state = some out) :
      BasicAt file catalog env layout schema info caller state ctx item out []
  | getter {site : BasicStatement.Site file} {call id args value out}
      (source : ApplicationBasic.GetterReading site call) (scope : site.catalog = catalog)
      (edge : Locking.Direct info caller id) (positive : 0 < id)
      (action : id ≤ catalog.library.protectedRoutineCount)
      (callee : call.header.callee = .packageFunction id)
      (fits : schema.Fits state.shared.globals)
      (reached : Evaluated (expressionActualOps (callerAt site.ctx.model))
        (ApplicationBasic.getterRhs site call).expression.nested
        (env.functions.bodies state.shared.globals) (state.state layout)
        (call.entry file (ApplicationBasic.frame site).rhs (ApplicationBasic.frame site).kind ReadExpression.term).key
        args value)
      (wrote : (ApplicationBasic.getterRhs site call).evaluate site.ctx.model
        (env.functions.bodies state.shared.globals) (state.state layout) = some value)
      (ran : (ApplicationBasic.getterStatement site call).run site.ctx.model env layout state = some out) :
      BasicAt file catalog env layout schema info caller state site.ctx.model
        (ApplicationBasic.getterStatement site call) out [.getter id state.shared.globals args value]

/-- Every valid trace must include the selected getter. The ordinary
route is impossible regardless of what another condition reader accepts. -/
theorem BasicAt.getter_required {file catalog env layout schema info caller state ctx item out events}
    (trace : BasicAt file catalog env layout schema info caller state ctx item out events)
    (selected : GetterHead file catalog ctx item) :
    ∃ id args value, events = [.getter id state.shared.globals args value] := by
  cases trace with
  | ordinary _ absent => exact False.elim (absent selected)
  | getter => exact ⟨_, _, _, rfl⟩

/-- Invert the executed assignment itself. No independent starting frame
or call evaluation may substitute for the one at this visit. -/
theorem getter_at {file catalog ctx item layout info caller} {schema : StateSchema}
    {env : Statements.Environment} {state out : Statements.Runtime}
    (selected : GetterHead file catalog ctx item)
    (fits : schema.Fits state.shared.globals)
    (edges : Locking.BasicEdges info caller item)
    (ran : item.run ctx env layout state = some out) :
    ∃ events, BasicAt file catalog env layout schema info caller state ctx item out events := by
  cases selected with
  | @selected site call read scope =>
    change Locking.ExpressionEdges info caller (ApplicationBasic.getterRhs site call).expression at edges
    rw [ApplicationBasic.getterRhs, Getter.assignmentRhs_expression] at edges
    obtain ⟨id, callee, edge, positive, action⟩ := getter_edge read.source read.context.library edges
    have assignment := ran
    rw [ApplicationBasic.getterStatement, Statements.Statement.run] at assignment
    obtain ⟨value, wrote, _⟩ := Option.bind_eq_some_iff.mp assignment
    have root := wrote
    rw [Assignments.Rhs.evaluate, ApplicationBasic.getterRhs, Getter.assignmentRhs_expression] at root
    obtain ⟨args, reached⟩ := evaluated (output_value (call := call) (file := file)
      (position := (ApplicationBasic.frame site).rhs) (kind := (ApplicationBasic.frame site).kind) root)
    refine ⟨_, .getter read scope edge positive (scope ▸ action) callee fits (args := args) (value := value)
      ?_ wrote ran⟩
    rw [ApplicationBasic.getterRhs, Getter.assignmentRhs_expression]
    exact reached

theorem basic_at {file catalog ctx item layout info caller before after reference lengths}
    {schema : StateSchema} {env : Statements.Environment} {state out : Statements.Runtime}
    (source : Statements.StepAt file ctx catalog (env.functions.bodies reference) lengths before item after)
    (fits : schema.Fits state.shared.globals)
    (edges : Locking.BasicEdges info caller item)
    (ran : item.run ctx env layout state = some out) :
    ∃ events, BasicAt file catalog env layout schema info caller state ctx item out events := by
  by_cases selected : GetterHead file catalog ctx item
  · exact getter_at selected fits edges ran
  · exact ⟨[], .ordinary source selected ran⟩

/-- A structural execution on the actual program. The continuation starts
after the selected child and after copy-back. Each loop contributes the
concatenation of its actual body executions in the captured iteration order. -/
def Order (file : OriginalFile) (catalog : Visibility.Catalog) (env : Statements.Environment)
    (layout : FrameLayout) (schema : StateSchema) (info : Metadata) (caller : Locking.Caller) :
    Block → ParseContext → Statements.Runtime → Statements.Runtime → List Visit → Prop
  | .empty, _, state, out, events => out = state ∧ events = []
  | .basic item rest, ctx, state, out, events =>
    ∃ next front back, BasicAt file catalog env layout schema info caller state ctx item next front ∧
      Order file catalog env layout schema info caller rest ctx next out back ∧ events = front ++ back
  | .procedure call rest, ctx, state, out, events =>
    ∃ next front back, ProcedureAt ctx env layout schema state call next front ∧
      Locking.ProcedureEdges info caller call ∧ call.run ctx env layout state = some next ∧
      Order file catalog env layout schema info caller rest ctx next out back ∧ events = front ++ back
  | .conditional arm yes no rest, ctx, state, out, events =>
    ∃ truth next front back,
      arm.choose ctx (env.functions.bodies state.shared.globals) (state.state layout) = some truth ∧
      (if truth then Order file catalog env layout schema info caller yes ctx state next front
       else Order file catalog env layout schema info caller no ctx state next front) ∧
      Order file catalog env layout schema info caller rest ctx next out back ∧ events = front ++ back
  | .iteration inner index header body rest, ctx, state, out, events =>
    ∃ next front back, header.Visits ctx env layout index
      (Order file catalog env layout schema info caller body inner) state next front ∧
      Order file catalog env layout schema info caller rest ctx next out back ∧ events = front ++ back

theorem Order.execution {file catalog env layout schema info caller code ctx state out events}
    (order : Order file catalog env layout schema info caller code ctx state out events) :
    code.run ctx env layout state = some out := by
  induction code generalizing ctx state out events with
  | empty =>
    rw [Order] at order
    rw [order.1]
    rfl
  | basic item rest ih =>
    rw [Order] at order
    obtain ⟨next, _, _, head, tail, _⟩ := order
    have ran : item.run ctx env layout state = some next := by
      cases head <;> assumption
    exact Option.bind_eq_some_iff.mpr ⟨next, ran, ih tail⟩
  | procedure call rest ih =>
    rw [Order] at order
    obtain ⟨next, _, _, _, _, ran, tail, _⟩ := order
    exact Option.bind_eq_some_iff.mpr ⟨next, ran, ih tail⟩
  | conditional arm yes no rest left right tail =>
    rw [Order] at order
    obtain ⟨truth, next, _, _, chosen, branch, later, _⟩ := order
    cases truth
    · exact Option.bind_eq_some_iff.mpr ⟨false, chosen, Option.bind_eq_some_iff.mpr ⟨next, right branch, tail later⟩⟩
    · exact Option.bind_eq_some_iff.mpr ⟨true, chosen, Option.bind_eq_some_iff.mpr ⟨next, left branch, tail later⟩⟩
  | iteration inner index header body rest inside tail =>
    rw [Order] at order
    obtain ⟨next, _, _, steps, later, _⟩ := order
    have ran : header.run ctx env layout index (fun s => body.run inner env layout s) state = some next :=
      steps.execution (fun _ _ _ observed => inside observed)
    exact Option.bind_eq_some_iff.mpr ⟨next, ran, tail later⟩

end Silver.Packages.ProtectedObjects.EnvironmentTrace
