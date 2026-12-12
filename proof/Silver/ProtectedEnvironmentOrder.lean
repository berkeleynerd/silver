module

public import Silver.ProtectedEnvironmentCalls
public import Silver.ProtectedEnvironmentLoops

@[expose] public section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open Compose Predicate PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ExpressionFunctions ControlBlocks

/-- Ordinary leaves use their ordinary reader. A whole-call assignment
carries the original protected key and its actual evaluated vector. -/
inductive BasicAt (file : OriginalFile) (catalog : Visibility.Catalog) (env : Statements.Environment)
    (layout : FrameLayout) (schema : StateSchema) (info : Metadata) (caller : Locking.Caller)
    (state : Statements.Runtime) : ParseContext → Statements.Statement → Statements.Runtime → List Visit → Prop
  | ordinary {ctx item before after out static lengths}
      (source : Statements.StepAt file ctx catalog static lengths before item after)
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

theorem getter_at {file site call} (read : ApplicationBasic.GetterReading (file := file) site call)
    {catalog layout schema reference info caller} {env : Statements.Environment} {state out : Statements.Runtime}
    (scope : site.catalog = catalog)
    (same : site.sources.bodies site.catalog = env.functions.bodies reference)
    (functions : env.functions.Valid schema)
    (fits : state.Fits site.ctx.model layout schema (site.ctx.model.flow site.before.scan.facts))
    (edges : Locking.BasicEdges info caller (ApplicationBasic.getterStatement site call))
    (ran : (ApplicationBasic.getterStatement site call).run site.ctx.model env layout state = some out) :
    ∃ events, BasicAt file catalog env layout schema info caller state site.ctx.model
      (ApplicationBasic.getterStatement site call) out events := by
  have range := ApplicationBasic.rhs_range site read.start read.bound read.assignment
  have permission : (callerAt site.ctx.model).Allows (site.ctx.model.flow site.before.scan.facts) (state.state layout) :=
    ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
  have declarations : SameDeclarations (site.sources.bodies site.catalog) (env.functions.bodies state.shared.globals) := by
    rw [same]
    exact env.functions.bodies_declarations reference state.shared.globals
  obtain ⟨value, executed, contained⟩ := read.source.execute_bodies range.1 range.2 read.valid
    read.completed read.declarations
    (fun _ _ _ later bound source =>
      ApplicationBasic.input_checked site read.context (Nat.le_trans range.1 (Nat.le_of_lt later)) bound source)
    declarations (fun _ _ selected _ => (Prefix.ready functions).sound fits.globals selected _) _ permission
  change Locking.ExpressionEdges info caller (ApplicationBasic.getterRhs site call).expression at edges
  rw [ApplicationBasic.getterRhs, Getter.assignmentRhs_expression] at edges
  obtain ⟨id, selected, edge, positive, action⟩ := getter_edge read.source read.context.library edges
  obtain ⟨args, reached⟩ := evaluated executed
  refine ⟨_, .getter read scope edge positive (scope ▸ action) selected fits.globals (args := args) (value := value)
    ?_ ?_ ran⟩
  · rw [ApplicationBasic.getterRhs, Getter.assignmentRhs_expression]
    exact reached
  · exact Getter.assignmentRhs_evaluate read.source.header.result.1
      (read.source.header.result_bounded read.context.library read.completed) executed contained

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
