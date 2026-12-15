module

public import Silver.ScalarCallLoopHeader

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Loops
open Predicate Packages Statements

/-- A trace records every invocation, in fold order, including a body which
has no externally visible effects. The binder is restored before the next
element is selected. Array elements are projected from that iteration's store. -/
inductive Iterations (layout : FrameLayout) (index : Nat) (project : Runtime → Int → Int)
    (body : Runtime → Runtime → List α → Prop) : Runtime → List Int → Runtime → List α → Prop
  | nil (state) : Iterations layout index project body state [] state []
  | cons {state value rest finish out first later}
      (step : body (enter layout index (project state value) state) finish first)
      (tail : Iterations layout index project body (restore layout index state finish) rest out later) :
      Iterations layout index project body state (value :: rest) out (first ++ later)

/-- Counted endpoints are evaluated once in the same entry frame. Both
forms of range iteration use the actual order, including reverse and null. -/
def Header.Visits (ctx : ParseContext) (env : Statements.Environment) (layout : FrameLayout) (index : Nat)
    (body : Runtime → Runtime → List α → Prop) (state out : Runtime) (events : List α) : Header → Prop
  | .counted reverse lower upper =>
    ∃ a b, lower.evaluate (callerAt ctx) (env.functions.bodies state.shared.globals) (state.state layout) = some a ∧
      upper.evaluate (callerAt ctx) (env.functions.bodies state.shared.globals) (state.state layout) = some b ∧
      Iterations layout index (fun _ x => x) body state (Integer.iterationValues reverse a b) out events
  | .range reverse bounds =>
    Iterations layout index (fun _ x => x) body state (Integer.iterationValues reverse bounds.lower bounds.upper) out events
  | .array reverse descriptor =>
    Iterations layout index (fun current component => descriptor.project (current.shared.view layout).integers component)
      body state (Integer.iterationValues reverse descriptor.bounds.lower descriptor.bounds.upper) out events

theorem Iterations.execution {layout index project}
    {traced : Runtime → Runtime → List α → Prop} {body : Runtime → Option Runtime}
    {state values out events}
    (history : Iterations layout index project traced state values out events)
    (executed : ∀ s t xs, traced s t xs → body s = some t) :
    run (fun s x => iteration layout index body s (project s x)) state values = some out := by
  induction history with
  | nil => rfl
  | cons step _ ih =>
    rw [run]
    simp only [iteration, executed _ _ _ step, Option.map_some, Option.bind_eq_bind, Option.bind_some]
    exact ih

theorem Header.Visits.execution {ctx env layout index header state out events}
    {traced : Runtime → Runtime → List α → Prop} {body : Runtime → Option Runtime}
    (history : Header.Visits ctx env layout index traced state out events header)
    (executed : ∀ s t xs, traced s t xs → body s = some t) :
    Header.run ctx env layout index body state header = some out := by
  cases header with
  | counted reverse lower upper =>
    obtain ⟨a, b, lo, hi, folded⟩ := history
    rw [Header.run, lo]
    change (upper.evaluate (callerAt ctx) (env.functions.bodies state.shared.globals) (state.state layout)).bind _ = _
    rw [hi]
    exact folded.execution executed
  | range | array => exact Iterations.execution history executed

private theorem iterations_of_run {layout index} {project : Runtime → Int → Int}
    {traced : Runtime → Runtime → List α → Prop} {body : Runtime → Option Runtime}
    (complete : ∀ s t, body s = some t → ∃ events, traced s t events)
    {values state out}
    (ran : run (fun s x => iteration layout index body s (project s x)) state values = some out) :
    ∃ events, Iterations layout index project traced state values out events := by
  induction values generalizing state with
  | nil =>
    cases ran
    exact ⟨[], .nil _⟩
  | cons value rest ih =>
    obtain ⟨next, first, later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨finish, executed, rfl⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨_, events⟩ := complete _ _ executed
    obtain ⟨_, tail⟩ := ih later
    exact ⟨_, .cons events tail⟩

private theorem visits_of_run {ctx env layout index header state out}
    {traced : Runtime → Runtime → List α → Prop} {body : Runtime → Option Runtime}
    (complete : ∀ s t, body s = some t → ∃ events, traced s t events)
    (ran : Header.run ctx env layout index body state header = some out) :
    ∃ events, header.Visits ctx env layout index traced state out events := by
  cases header with
  | counted reverse lower upper =>
    obtain ⟨a, lo, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, hi, fold⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, steps⟩ := iterations_of_run (project := fun _ x => x) complete fold
    exact ⟨_, a, b, lo, hi, steps⟩
  | range => exact iterations_of_run (project := fun _ x => x) complete ran
  | array _ descriptor =>
    exact iterations_of_run
      (project := fun current component => descriptor.project (current.shared.view layout).integers component)
      complete ran

/-- Use the proved loop invariant to restrict the evaluator to fitting
inputs. The restricted evaluator succeeds on every reached iteration, so
inverting its fold recovers the exact sequence of original body runs.
No facts about the body on unreachable, ill-typed states are assumed. -/
theorem Header.visits {file : OriginalFile} {ctx inner : ParseContext}
    {schema : StateSchema} {layout : FrameLayout} {env : Statements.Environment} {reference : Frame}
    {before after : Flow} {index identity : Nat} {header : Header}
    {body : Runtime → Option Runtime} {state : Runtime} {traced : Runtime → Runtime → List α → Prop}
    (operands : header.Operands file ctx)
    (checked : header.check ctx (env.functions.bodies reference) before index = true)
    (functions : env.functions.Valid schema)
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index header.bounds)
    (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ current, current.Fits inner layout schema (header.entry ctx before index) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result)
    (observed : ∀ current, current.Fits inner layout schema (header.entry ctx before index) →
      ∀ result, body current = some result → ∃ events, traced current result events)
    (fits : state.Fits ctx layout schema before) :
    ∃ out events, header.Visits ctx env layout index traced state out events ∧
      out.Fits ctx layout schema (header.exit ctx before after) := by
  classical
  let guarded := fun s : Runtime =>
    if s.Fits inner layout schema (header.entry ctx before index) then body s else none
  have enabled : ∀ s : Runtime, s.Fits inner layout schema (header.entry ctx before index) →
      ∃ t, guarded s = some t ∧ t.Fits inner layout schema after ∧
        Progress inner.analysis layout s t := by
    intro s fit
    simpa only [guarded, fit, ↓reduceIte] using bodySound s fit
  obtain ⟨out, ran, fitted, _⟩ := header.run_sound operands checked functions context localIndex analysis names enabled fits
  have complete : ∀ s t, guarded s = some t → ∃ events, traced s t events := by
    intro s t executed
    dsimp only [guarded] at executed
    split at executed
    · exact observed s (by assumption) t executed
    · contradiction
  obtain ⟨events, trace⟩ := visits_of_run complete ran
  exact ⟨out, events, trace, fitted⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Loops
