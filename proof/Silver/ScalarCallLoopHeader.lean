module

public import Silver.ScalarCallLoopFlow
public import Silver.ScalarCallMixedExecution
public import Silver.ScalarCallExpressionObligations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Loops
open Predicate Packages Statements

/-- Range queries retain their captured endpoint values without pretending
that those values were literal operands in the author's source. Array
iteration retains the selected descriptor and reads its actual component. -/
inductive Header
  | counted (reverse : Bool) (lower upper : CheckedInteger)
  | range (reverse : Bool) (bounds : Integer.Interval)
  | array (reverse : Bool) (descriptor : Integer.ArrayDescriptor)

def Header.bounds : Header → Integer.Interval
  | .counted _ lower upper => Integer.loopBounds lower.bounds upper.bounds
  | .range _ bounds => Integer.loopBounds (.singleton bounds.lower) (.singleton bounds.upper)
  | .array _ descriptor => descriptor.componentBounds

def Header.entry (ctx : ParseContext) (before : Flow) (index : Nat) : Header → Flow
  | .counted _ lower upper => loopEntry ctx.analysis before index (Integer.loopBounds lower.bounds upper.bounds)
  | .range _ bounds => loopEntry ctx.analysis before index
      (Integer.loopBounds (.singleton bounds.lower) (.singleton bounds.upper))
  | .array _ descriptor => arrayLoopEntry ctx.analysis before index descriptor.componentBounds

def Header.exit (ctx : ParseContext) (before after : Flow) : Header → Flow
  | .counted _ lower upper => loopExit ctx.analysis before after lower.bounds upper.bounds
  | .range _ bounds => loopExit ctx.analysis before after (.singleton bounds.lower) (.singleton bounds.upper)
  | .array _ _ => arrayLoopExit ctx.analysis before after

def infer (ctx : ParseContext) (bodies : Bodies) (flow : Flow) (value : CheckedInteger) : Option Integer.Interval :=
  value.original.value.term.infer
    (checkAt (expressionActualOps (callerAt ctx)) value.original.value.entries bodies) flow

def Header.check (ctx : ParseContext) (bodies : Bodies) (flow : Flow) (index : Nat) : Header → Bool
  | .counted _ lower upper => decide (infer ctx bodies flow lower = some lower.bounds) &&
      decide (infer ctx bodies flow upper = some upper.bounds)
  | .range _ bounds => decide bounds.Bounded
  | .array _ descriptor => arrayLoopReady ctx.analysis flow index descriptor

def boundChecks (ctx : ParseContext) (bodies : Bodies) (flow : Flow) (value : CheckedInteger) : List Obligation :=
  value.original.value.term.obligations
    (checkAt (expressionActualOps (callerAt ctx)) value.original.value.entries bodies)
    (expressionCallObligations (callerAt ctx) value.original.value.entries bodies) flow

def Header.obligations (ctx : ParseContext) (bodies : Bodies) (flow : Flow) : Header → List Obligation
  | .counted _ lower upper => boundChecks ctx bodies flow lower ++ boundChecks ctx bodies flow upper
  | .range _ _ | .array _ _ => []

theorem Header.discharged {ctx bodies flow index header}
    (checked : Header.check ctx bodies flow index header = true) :
    discharged (header.obligations ctx bodies flow) = true := by
  cases header with
  | counted reverse lower upper =>
    have both := Bool.and_eq_true_iff.mp checked
    rw [Header.obligations, discharged_append, boundChecks, boundChecks,
      integer_expression_obligations (of_decide_eq_true both.1),
      integer_expression_obligations (of_decide_eq_true both.2)]
    rfl
  | range | array => rfl

/-- These are the original expression readings consumed by a counted
header. The native header relation must additionally supply its tokens,
masking and captured Range/array identity. -/
def Header.Operands (file : OriginalFile) (ctx : ParseContext) : Header → Prop
  | .counted _ lower upper =>
    (∃ start, Facts file (callerAt ctx) ExpressionActual.integer start lower.original) ∧
    (∃ start, Facts file (callerAt ctx) ExpressionActual.integer start upper.original)
  | .range _ _ | .array _ _ => True

def Header.run (ctx : ParseContext) (env : Statements.Environment) (layout : FrameLayout) (index : Nat)
    (body : Runtime → Option Runtime) (state : Runtime) : Header → Option Runtime
  | .counted reverse lower upper => do
    let a ← lower.evaluate (callerAt ctx) (env.functions.bodies state.shared.globals) (state.state layout)
    let b ← upper.evaluate (callerAt ctx) (env.functions.bodies state.shared.globals) (state.state layout)
    Loops.run (iteration layout index body) state (Integer.iterationValues reverse a b)
  | .range reverse bounds =>
    Loops.run (iteration layout index body) state (Integer.iterationValues reverse bounds.lower bounds.upper)
  | .array reverse descriptor =>
    Loops.run (fun current component => iteration layout index body current
      (descriptor.project (current.shared.view layout).integers component)) state
      (Integer.iterationValues reverse descriptor.bounds.lower descriptor.bounds.upper)

theorem boundValue {file : OriginalFile} {ctx : ParseContext} {static reached : Bodies}
    {flow : Flow} {value : CheckedInteger} {state : State}
    (original : ∃ start, Facts file (callerAt ctx) ExpressionActual.integer start value.original)
    (checked : infer ctx static flow value = some value.bounds)
    (same : SameDeclarations static reached)
    (safe : ∀ id body, reached id = some body → ∀ f, body.Sound ((callerAt ctx).Allows f))
    (allowed : (callerAt ctx).Allows flow state) :
    ∃ result, value.evaluate (callerAt ctx) reached state = some result ∧ value.bounds.Contains result := by
  obtain ⟨_, facts⟩ := original
  unfold infer at checked
  rw [checkAt_declarations _ _ same] at checked
  exact value.original.value.term.sound
    (checked_execution (expressionActualOps_sound (callerAt ctx)) facts.readable safe) allowed checked

/-- Captured bounds are evaluated once in the same incoming store. The
complete checked body contract applies afresh to every iteration and keeps
the caller's actual argument/rejection flags. -/
theorem Header.run_sound {file : OriginalFile} {ctx inner : ParseContext}
    {schema : StateSchema} {layout : FrameLayout} {env : Statements.Environment} {reference : Frame}
    {before after : Flow} {possibleOutput : Bool} {index identity : Nat} {header : Header}
    {body : Runtime → Option Runtime} {state : Runtime}
    (operands : header.Operands file ctx)
    (checked : header.check ctx (env.functions.bodies reference) before index = true)
    (functions : env.functions.Valid schema)
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index header.bounds)
    (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ current, current.Fits inner layout schema (header.entry ctx before index) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result possibleOutput)
    (fits : state.Fits ctx layout schema before) :
    ∃ result, header.run ctx env layout index body state = some result ∧
      result.Fits ctx layout schema (header.exit ctx before after) ∧
      Progress ctx.analysis layout state result possibleOutput := by
  cases header with
  | counted reverse lower upper =>
    have both := Bool.and_eq_true_iff.mp checked
    have permission : (callerAt ctx).Allows before (state.state layout) :=
      ⟨trivial, fits.strings, state.effects.contains .reject, fits.allowed⟩
    have safe := fun id b (hit : env.functions.bodies state.shared.globals id = some b) (f : Flow) =>
      (ExpressionFunctions.Prefix.ready functions).sound fits.globals hit ((callerAt ctx).Allows f)
    have same := env.functions.bodies_declarations reference state.shared.globals
    obtain ⟨a, lowRead, low⟩ := boundValue operands.1 (of_decide_eq_true both.1) same safe permission
    obtain ⟨b, highRead, high⟩ := boundValue operands.2 (of_decide_eq_true both.2) same safe permission
    obtain ⟨result, ran, final, progress⟩ := counted_sound (reverse := reverse) context localIndex analysis names bodySound fits low high
    refine ⟨result, ?_, final, progress⟩
    rw [Header.run, lowRead]
    change (upper.evaluate (callerAt ctx) (env.functions.bodies state.shared.globals) (state.state layout)).bind _ = _
    rw [highRead]
    exact ran
  | range reverse bounds =>
    exact counted_sound (reverse := reverse) context localIndex analysis names bodySound fits
      ((Integer.Interval.singleton_contains _ _).mpr rfl) ((Integer.Interval.singleton_contains _ _).mpr rfl)
  | array reverse descriptor => exact array_sound (reverse := reverse) context localIndex analysis names bodySound fits checked

/-- Evaluating a header has no writes or effects; every iteration preserves
its input, extends the trace and restores the old binder. -/
theorem Header.progress {ctx : ParseContext} {env : Statements.Environment} {layout : FrameLayout}
    {index : Nat} {header : Header} {body : Runtime → Option Runtime} {state result : Runtime}
    (unique : layout.Injective)
    (bodyProgress : ∀ before after, body before = some after →
      Progress (ctx.analysis.withIndex index header.bounds) layout before after)
    (ran : header.run ctx env layout index body state = some result) :
    Progress ctx.analysis layout state result := by
  cases header with
  | counted reverse lower upper =>
    obtain ⟨a, _, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, _, rest⟩ := Option.bind_eq_some_iff.mp tail
    exact run_progress (fun _ _ _ found => iteration_progress unique bodyProgress found) rest
  | range => exact run_progress (fun _ _ _ found => iteration_progress unique bodyProgress found) ran
  | array => exact run_progress (fun _ _ _ found => iteration_progress unique bodyProgress found) ran

end Silver.ScalarFunctions.Occurrence.Mixed.Loops
