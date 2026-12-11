module

public import Silver.ScalarCallMixedConditions

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open PackageBindings Packages

structure CheckedBoolean where
  original : Parsed BooleanOperand
  flows : OutcomeFlows

def checkBoolean (g : Grammar text BooleanOperand) (caller : Caller) (bodies : Bodies) (p : Nat)
    (flow : Predicate.Flow) : Option CheckedBoolean := do
  let original ← g.read p
  let checker := checkAt (expressionActualOps caller) original.value.entries bodies
  let flows ← original.value.term.analyze caller checker flow
  some ⟨original, flows⟩

def CheckedBoolean.evaluate (checked : CheckedBoolean) (caller : Caller) (bodies : Bodies) (state : State) : Option Bool :=
  checked.original.value.term.evaluate (evaluateAt (expressionActualOps caller) checked.original.value.entries bodies) state

theorem checkedBoolean_sound {file : OriginalFile} {caller} {g : Grammar file.prefixBytes BooleanOperand}
    {static reached : Bodies} {p flow checked} (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (source : g.Original caller ExpressionActual.boolean) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ incoming, body.Sound (caller.Allows incoming))
    (accepted : checkBoolean g caller static p flow = some checked) {state} (allowed : caller.Allows flow state) :
    g.At p checked.original ∧ Facts file caller ExpressionActual.boolean p checked.original ∧
      ∃ value, checked.evaluate caller reached state = some value ∧ caller.Allows (checked.flows value) state := by
  obtain ⟨r, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨flows, analyzed, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have original := (g.recognizes bounded).mp parsed
  have facts := source started bounded original
  change r.value.term.analyze caller (checkAt (expressionActualOps caller) r.value.entries static) flow = some flows at analyzed
  rw [checkAt_declarations _ _ same] at analyzed
  exact ⟨original, facts, r.value.term.sound
    (checked_execution (expressionActualOps_sound caller) facts.readable safe) facts.term allowed analyzed⟩

theorem checkedBoolean_main {file : OriginalFile} {ctx : Predicate.ParseContext} {catalog defs packages schema p flow checked}
    {g : Grammar file.prefixBytes BooleanOperand} {input validInput rejected ordinary} {reached : Applications.Execution}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (source : g.Original (callerAt ctx) ExpressionActual.boolean)
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    (accepted : checkBoolean g (callerAt ctx) (selectedBodies catalog defs packages (initialState schema)) p flow = some checked)
    (execution : Applications.ExecutionSound schema ctx.names.shape ctx.analysis flow input validInput rejected reached ordinary) :
    g.At p checked.original ∧ Facts file (callerAt ctx) ExpressionActual.boolean p checked.original ∧
      ∃ value, checked.evaluate (callerAt ctx) (selectedBodies catalog defs packages reached.globals) (mainState reached input validInput) =
        some value ∧ (callerAt ctx).Allows (checked.flows value) (mainState reached input validInput) :=
  checkedBoolean_sound started bounded source (selectedBodies_declarations catalog defs packages (initialState schema) reached.globals)
    (fun _ _ selected _ => selectedBodies_sound locals safe execution.globals selected _) accepted
    ⟨trivial, execution.state, _, execution.next, execution.scalars⟩

theorem checkedBoolean_package {world : ScalarProcedures.World} {file : OriginalFile} {ctx : Predicate.ParseContext} {catalog defs packages schema p flow checked}
    {g : Grammar file.prefixBytes BooleanOperand} {before reached : SharedState} {layout : FrameLayout} {ordinary}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (source : g.Original (callerAt ctx) ExpressionActual.boolean)
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    (accepted : checkBoolean g (callerAt ctx) (selectedBodies catalog defs packages (initialState schema)) p flow = some checked)
    (closed : ctx.names.shape = Bindings.emptyShape) (execution : SharedStepSound schema layout ctx.analysis flow before reached ordinary world) :
    g.At p checked.original ∧ Facts file (callerAt ctx) ExpressionActual.boolean p checked.original ∧
      ∃ value, checked.evaluate (callerAt ctx) (selectedBodies catalog defs packages reached.globals) (scalarState (reached.view layout) world) =
        some value ∧ (callerAt ctx).Allows (checked.flows value) (scalarState (reached.view layout) world) := by
  apply checkedBoolean_sound started bounded source (selectedBodies_declarations catalog defs packages (initialState schema) reached.globals)
    (fun _ _ selected _ => selectedBodies_sound locals safe execution.globals selected _) accepted
  refine ⟨trivial, ?_, false, execution.allowed⟩
  change Bindings.Fits ctx.names.shape world.input Bindings.emptyValues
  rw [closed]
  exact Bindings.empty_fits world.input

end Silver.ScalarFunctions.Occurrence.Mixed
