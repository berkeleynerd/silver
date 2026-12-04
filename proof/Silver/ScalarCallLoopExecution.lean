module

public import Silver.ScalarCallStatementRuntime
public import Silver.PackageIterationSafety

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Loops
open Predicate Packages Statements

/-- Body execution preserves the input and readonly scalars. Its exact event
suffix respects the source's output bound whenever the input is invalid. -/
structure Progress (analysis : Integer.Analysis) (layout : FrameLayout)
    (before after : Runtime) (possibleOutput : Bool := true) : Prop where
  input : after.input = before.input
  inputValid : after.inputValid = before.inputValid
  extension : ProcedureEffects.Extension before.inputValid possibleOutput before.effects after.effects
  readonly : ∀ index, analysis.mutable index = false →
    (after.shared.view layout).integers index = (before.shared.view layout).integers index

/-- Structural progress on a raw successful run only identifies its suffix.
The accepted source and its fitting inputs supply a tighter bound. -/
theorem Progress.ofAppend {analysis : Integer.Analysis} {layout : FrameLayout} {before after : Runtime}
    (input : after.input = before.input) (valid : after.inputValid = before.inputValid)
    (append : ∃ emitted, after.effects = before.effects ++ emitted)
    (readonly : ∀ index, analysis.mutable index = false →
      (after.shared.view layout).integers index = (before.shared.view layout).integers index) :
    Progress analysis layout before after := by
  obtain ⟨fresh, appended⟩ := append
  exact ⟨input, valid, ⟨fresh, appended, fun _ impossible => Bool.noConfusion impossible⟩, readonly⟩

theorem Progress.effects {analysis layout before after possibleOutput}
    (p : Progress analysis layout before after possibleOutput) :
    ∃ emitted, after.effects = before.effects ++ emitted :=
  let ⟨fresh, appended, _⟩ := p.extension
  ⟨fresh, appended⟩

theorem Progress.refl (analysis : Integer.Analysis) (layout : FrameLayout)
    (state : Runtime) {possibleOutput : Bool} : Progress analysis layout state state possibleOutput :=
  ⟨rfl, rfl, (ProcedureEffects.Extension.same state.inputValid state.effects).weaken (fun _ => rfl), fun _ _ => rfl⟩

theorem Progress.trans {analysis layout a b c possibleOutput}
    (first : Progress analysis layout a b possibleOutput) (second : Progress analysis layout b c possibleOutput) :
    Progress analysis layout a c possibleOutput := by
  have following := second.extension
  rw [first.inputValid] at following
  refine ⟨second.input.trans first.input, second.inputValid.trans first.inputValid, ?_,
    fun index fixed => (second.readonly index fixed).trans (first.readonly index fixed)⟩
  simpa only [Bool.or_self] using first.extension.trans following

theorem Progress.path {analysis layout before after possibleOutput} {path : PathFacts.Context}
    (progress : Progress analysis layout before after possibleOutput)
    (allowed : path.Allows before.inputValid before.input.length (before.effects.contains .reject)) :
    path.Allows after.inputValid after.input.length (after.effects.contains .reject) := by
  rw [progress.input, progress.inputValid]
  obtain ⟨emitted, appended⟩ := progress.effects
  rw [appended, List.contains_append]
  cases valid : before.inputValid with
  | true => simpa only [valid, PathFacts.Context.Allows, ↓reduceIte] using allowed
  | false =>
    simp only [valid, PathFacts.Context.Allows, Bool.false_eq_true, ↓reduceIte] at allowed ⊢
    exact ⟨allowed.1, allowed.2.1, fun required => by rw [allowed.2.2 required]; rfl⟩

def enter (layout : FrameLayout) (index : Nat) (value : Int) (state : Runtime) : Runtime :=
  {state with shared := state.shared.write (layout.place (.integer index)) (.integer value)}

def restore (layout : FrameLayout) (index : Nat) (before after : Runtime) : Runtime :=
  {after with shared := (after.shared.write (layout.place (.integer index))
    (before.shared.read (layout.place (.integer index))))}

def iteration (layout : FrameLayout) (index : Nat) (body : Runtime → Option Runtime)
    (state : Runtime) (value : Int) : Option Runtime :=
  (body (enter layout index value state)).map (restore layout index state)

/-- A checked finite fold. The bound values are supplied once, before this
fold; evaluating a body cannot cause a bound expression to run again. -/
def run (step : Runtime → Int → Option Runtime) (state : Runtime) : List Int → Option Runtime
  | [] => some state
  | value :: rest => do
    let next ← step state value
    run step next rest

theorem enter_fits {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout}
    {before : Flow} {index identity : Nat} {bounds : Integer.Interval} {state : Runtime} {value : Int}
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index bounds)
    (names : inner.names.shape = ctx.names.shape)
    (fits : state.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩)
    (within : bounds.Contains value) :
    (enter layout index value state).Fits inner layout schema (loopEntry ctx.analysis before index bounds) := by
  let entered := enter layout index value state
  have enteredGlobals : schema.Fits entered.shared.globals := by
    simpa only [entered, enter, SharedState.local_integer_globals _ localIndex] using fits.globals
  have enteredDeclared : Integer.Fits inner.analysis.declared (entered.shared.view layout).integers := by
    rw [analysis]
    change Integer.Fits (ctx.analysis.withIndex index bounds).declared
      ((state.shared.write (layout.place (.integer index)) (.integer value)).view layout).integers
    rw [state.shared.write_integer_view context.unique index value]
    exact Integer.put_fits fits.declared within
  have enteredAllowed : (loopEntry ctx.analysis before index bounds).Allows entered.inputValid
      entered.input.length (entered.effects.contains .reject) (entered.shared.view layout).integers := by
    refine ⟨?_, ?_⟩
    · simpa only [loopEntry, loopContext, Integer.Interval.contains_nonempty within,
        Bool.false_eq_true, ↓reduceIte, entered, enter] using fits.allowed.1
    · change Integer.Fits (Integer.put (ctx.analysis.widen before.scalars) index (some bounds))
        ((state.shared.write (layout.place (.integer index)) (.integer value)).view layout).integers
      rw [state.shared.write_integer_view context.unique index value]
      exact Integer.put_fits fits.allowed.2 within
  exact ⟨enteredGlobals, enteredDeclared, by simpa only [names, entered, enter] using fits.strings,
    enteredAllowed, fits.effects⟩

/-- The loop induction uses the actual body's full contract. It does not
assume a successful invocation for any particular input. -/
theorem iteration_sound {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout} {possibleOutput : Bool}
    {before after : Flow} {index identity : Nat} {bounds : Integer.Interval}
    {body : Runtime → Option Runtime} {state : Runtime} {value : Int}
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index bounds)
    (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ current, current.Fits inner layout schema (loopEntry ctx.analysis before index bounds) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result possibleOutput)
    (fits : state.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩)
    (within : bounds.Contains value) :
    ∃ result, iteration layout index body state value = some result ∧
      result.Fits ctx layout schema ⟨after.path, ctx.analysis.widen before.scalars⟩ ∧
      Progress ctx.analysis layout state result possibleOutput := by
  let entered := enter layout index value state
  have enteredFits := enter_fits context localIndex analysis names fits within
  obtain ⟨finished, executed, finishedFits, progressed⟩ := bodySound entered enteredFits
  let result := restore layout index state finished
  have globals : schema.Fits result.shared.globals := by
    simpa only [result, restore, SharedState.local_integer_globals _ localIndex] using finishedFits.globals
  have declared : Integer.Fits ctx.analysis.declared (result.shared.view layout).integers := by
    change Integer.Fits ctx.analysis.declared
      ((finished.shared.write (layout.place (.integer index))
        (state.shared.read (layout.place (.integer index)))).view layout).integers
    rw [state.shared.restore_integer_view context.unique finished.shared index]
    exact Integer.restore_fits fits.declared (analysis ▸ finishedFits.declared)
  have readonly : ∀ other, ctx.analysis.mutable other = false →
      (result.shared.view layout).integers other = (state.shared.view layout).integers other :=
    restored_iteration_readonly context.unique (analysis ▸ progressed.readonly)
  refine ⟨result, ?_, ?_, ?_⟩
  · simp only [iteration, ← show entered = enter layout index value state from rfl,
      executed, Option.map_some]
    rfl
  · exact ⟨globals, declared, by simpa only [names, result, restore] using finishedFits.strings,
      ⟨finishedFits.allowed.1, ctx.analysis.widen_closed fits.allowed.2 declared readonly⟩,
      finishedFits.effects⟩
  · exact ⟨progressed.input, progressed.inputValid, progressed.extension, readonly⟩

/-- All iterations retain writes to other objects, fixed String shapes and the
entire effect trace. The incoming path remains valid for the next iteration;
the final path is the body's exit only when an iteration actually executes. -/
theorem run_sound {ctx : ParseContext} {schema : StateSchema} {layout : FrameLayout} {possibleOutput : Bool}
    {ranges : Integer.Ranges} {before after : PathFacts.Context}
    {step : Runtime → Int → Option Runtime} {state : Runtime} {values : List Int}
    (body : ∀ value ∈ values, ∀ current, current.Fits ctx layout schema ⟨before, ranges⟩ →
      ∃ result, step current value = some result ∧ result.Fits ctx layout schema ⟨after, ranges⟩ ∧
        Progress ctx.analysis layout current result possibleOutput)
    (fits : state.Fits ctx layout schema ⟨before, ranges⟩) :
    ∃ result, run step state values = some result ∧
      result.Fits ctx layout schema ⟨if values = [] then before else after, ranges⟩ ∧
      Progress ctx.analysis layout state result possibleOutput := by
  induction values generalizing state with
  | nil => exact ⟨state, rfl, fits, Progress.refl _ _ _⟩
  | cons value rest ih =>
    obtain ⟨next, firstRun, firstFits, firstProgress⟩ := body value (by simp) state fits
    have nextFits : next.Fits ctx layout schema ⟨before, ranges⟩ :=
      ⟨firstFits.globals, firstFits.declared, firstFits.strings,
        ⟨firstProgress.path fits.allowed.1, firstFits.allowed.2⟩, firstFits.effects⟩
    obtain ⟨result, restRun, final, progress⟩ := ih
      (fun item member => body item (List.mem_cons_of_mem value member)) nextFits
    refine ⟨result, ?_, ?_, firstProgress.trans progress⟩
    · change (step state value).bind (fun next => run step next rest) = some result
      rw [firstRun]
      exact restRun
    by_cases empty : rest = []
    · subst rest
      cases restRun
      exact firstFits
    · simpa only [empty, List.cons_ne_nil, ↓reduceIte] using final

/-- Progress for a successful body is enough for the fold's structural
preservation facts; it is not an assumption that the body succeeds. -/
theorem iteration_progress {analysis : Integer.Analysis} {layout : FrameLayout}
    {index : Nat} {bounds : Integer.Interval} {body : Runtime → Option Runtime}
    {state result : Runtime} {value : Int}
    (unique : layout.Injective)
    (progress : ∀ before after, body before = some after →
      Progress (analysis.withIndex index bounds) layout before after)
    (ran : iteration layout index body state value = some result) :
    Progress analysis layout state result := by
  obtain ⟨finished, bodyRan, same⟩ := Option.map_eq_some_iff.mp ran
  cases same
  have moved := progress _ _ bodyRan
  refine ⟨moved.input, moved.inputValid, moved.extension, ?_⟩
  exact restored_iteration_readonly unique moved.readonly

theorem run_progress {analysis : Integer.Analysis} {layout : FrameLayout}
    {step : Runtime → Int → Option Runtime} {state result : Runtime} {values : List Int}
    (progress : ∀ before value after, step before value = some after → Progress analysis layout before after)
    (ran : run step state values = some result) : Progress analysis layout state result := by
  induction values generalizing state with
  | nil => cases ran; exact Progress.refl _ _ _
  | cons value rest ih =>
    obtain ⟨next, first, tail⟩ := Option.bind_eq_some_iff.mp ran
    exact (progress _ _ _ first).trans (ih tail)

end Silver.ScalarFunctions.Occurrence.Mixed.Loops
