module

public import Silver.ScalarCallMixedInputs

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open PackageBindings Packages

structure CheckedInteger where
  original : Parsed IntegerOperand
  bounds : Integer.Interval

def checkInteger (g : Grammar text IntegerOperand) (caller : Caller) (bodies : Bodies) (p : Nat)
    (flow : Predicate.Flow) : Option CheckedInteger := do
  let original ← g.read p
  let checker := checkAt (expressionActualOps caller) original.value.entries bodies
  let bounds ← original.value.term.infer checker flow
  some ⟨original, bounds⟩

def CheckedInteger.evaluate (checked : CheckedInteger) (caller : Caller) (bodies : Bodies) (state : State) : Option Int :=
  let evaluator := evaluateAt (expressionActualOps caller) checked.original.value.entries bodies
  checked.original.value.term.evaluate evaluator state

/-- Checking a whole mixed expression executes its own original call occurrences.
Each checked body is invoked in the reached frame, including calls in indices
and named actuals. The interval contains the value at the consuming expression. -/
theorem checkedInteger_sound {file : OriginalFile} {caller} {g : Grammar file.prefixBytes IntegerOperand}
    {static reached : Bodies} {p flow checked} (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (source : g.Original caller ExpressionActual.integer) (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ incoming, body.Sound (caller.Allows incoming))
    (accepted : checkInteger g caller static p flow = some checked) {state} (allowed : caller.Allows flow state) :
    g.At p checked.original ∧ Facts file caller ExpressionActual.integer p checked.original ∧
      ∃ value, checked.evaluate caller reached state = some value ∧ checked.bounds.Contains value := by
  obtain ⟨r, parsed, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨bounds, inferred, done⟩ := Option.bind_eq_some_iff.mp rest
  cases done
  have original := (g.recognizes bounded).mp parsed
  have table := source started bounded original
  change r.value.term.infer (checkAt (expressionActualOps caller) r.value.entries static) flow = some bounds at inferred
  rw [checkAt_declarations _ _ same] at inferred
  exact ⟨original, table, r.value.term.sound
    (checked_execution (expressionActualOps_sound caller) table.readable safe) allowed inferred⟩

theorem checkedInteger_main {file : OriginalFile} {ctx : Predicate.ParseContext} {catalog defs packages schema p flow checked}
    {g : Grammar file.prefixBytes IntegerOperand} {input validInput rejected ordinary} {reached : Applications.Execution}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (source : g.Original (callerAt ctx) ExpressionActual.integer)
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    (accepted : checkInteger g (callerAt ctx) (selectedBodies catalog defs packages (initialState schema)) p flow = some checked)
    (execution : Applications.ExecutionSound schema ctx.names.shape ctx.analysis flow input validInput rejected reached ordinary) :
    g.At p checked.original ∧ Facts file (callerAt ctx) ExpressionActual.integer p checked.original ∧
      ∃ value, checked.evaluate (callerAt ctx) (selectedBodies catalog defs packages reached.globals) (mainState reached input validInput) =
        some value ∧ checked.bounds.Contains value :=
  checkedInteger_sound started bounded source (selectedBodies_declarations catalog defs packages (initialState schema) reached.globals)
    (fun _ _ selected _ => selectedBodies_sound locals safe execution.globals selected _) accepted
    ⟨trivial, execution.state, _, execution.next, execution.scalars⟩

theorem checkedInteger_package {world : ScalarProcedures.World} {file : OriginalFile} {ctx : Predicate.ParseContext} {catalog defs packages schema p flow checked}
    {g : Grammar file.prefixBytes IntegerOperand} {before reached : SharedState} {layout : FrameLayout} {ordinary}
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1)
    (source : g.Original (callerAt ctx) ExpressionActual.integer)
    (locals : DefinitionsChecked [] defs) (safe : SummaryRoutinesSafeFrom schema .empty packages)
    (accepted : checkInteger g (callerAt ctx) (selectedBodies catalog defs packages (initialState schema)) p flow = some checked)
    (closed : ctx.names.shape = Bindings.emptyShape) (execution : SharedStepSound schema layout ctx.analysis flow before reached ordinary world) :
    g.At p checked.original ∧ Facts file (callerAt ctx) ExpressionActual.integer p checked.original ∧
      ∃ value, checked.evaluate (callerAt ctx) (selectedBodies catalog defs packages reached.globals) (scalarState (reached.view layout) world) =
        some value ∧ checked.bounds.Contains value := by
  apply checkedInteger_sound started bounded source (selectedBodies_declarations catalog defs packages (initialState schema) reached.globals)
    (fun _ _ selected _ => selectedBodies_sound locals safe execution.globals selected _) accepted
  refine ⟨trivial, ?_, false, execution.allowed⟩
  change Bindings.Fits ctx.names.shape world.input Bindings.emptyValues
  rw [closed]
  exact Bindings.empty_fits world.input

end Silver.ScalarFunctions.Occurrence.Mixed
