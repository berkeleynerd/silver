module

public import Silver.ScalarCallLoopExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Loops
open Predicate Packages Statements

/-- The two concrete bounds have already been evaluated in the incoming
state. Body analysis widens mutable cells; neither a prior iteration nor a
body guard can change the captured bounds or export an outer-index refinement. -/
theorem counted_sound {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout} {possibleOutput : Bool}
    {before after : Flow} {index identity : Nat} {lower upper : Integer.Interval}
    {body : Runtime → Option Runtime} {state : Runtime} {a b : Int} {reverse : Bool}
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index (Integer.loopBounds lower upper))
    (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ current,
      current.Fits inner layout schema (loopEntry ctx.analysis before index (Integer.loopBounds lower upper)) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result possibleOutput)
    (fits : state.Fits ctx layout schema before)
    (low : lower.Contains a) (high : upper.Contains b) :
    ∃ result, run (iteration layout index body) state (Integer.iterationValues reverse a b) = some result ∧
      result.Fits ctx layout schema (loopExit ctx.analysis before after lower upper) ∧
      Progress ctx.analysis layout state result possibleOutput := by
  by_cases empty : (Integer.loopBounds lower upper).isEmpty = true
  · have nil := Integer.iterationValues_empty (reverse := reverse) (Integer.loopBounds_empty low high empty)
    refine ⟨state, by rw [nil]; rfl, ?_, Progress.refl _ _ _⟩
    simpa only [loopExit, loopAfter, empty, ↓reduceIte] using fits
  · have widened : state.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩ :=
      ⟨fits.globals, fits.declared, fits.strings,
        ⟨fits.allowed.1, Integer.Analysis.widen_fits fits.allowed.2 fits.declared⟩, fits.effects⟩
    obtain ⟨result, ran, final, progress⟩ := run_sound
      (fun value member current fit => iteration_sound context localIndex analysis names bodySound fit
        (Integer.loopBounds_contains low high (Integer.iterationValues_contains member))) widened
    refine ⟨result, ran, ?_, progress⟩
    refine ⟨final.globals, final.declared, final.strings, ⟨?_, ?_⟩, final.effects⟩
    · change (loopAfter before.path after.path lower upper).Allows _ _ _
      simp only [loopAfter, empty, Bool.false_eq_true, ↓reduceIte]
      by_cases definite : Integer.loopDefinite lower upper = true
      · have inhabited := Integer.iterationValues_nonempty (reverse := reverse)
          (Integer.loopDefinite_nonempty low high definite)
        simpa only [definite, inhabited, ↓reduceIte] using final.allowed.1
      · simp only [definite, Bool.false_eq_true, ↓reduceIte]
        by_cases nil : Integer.iterationValues reverse a b = []
        · exact PathFacts.Context.join_left (by simpa only [nil, ↓reduceIte] using final.allowed.1)
        · exact PathFacts.Context.join_right (by simpa only [nil, ↓reduceIte] using final.allowed.1)
    · simpa only [loopExit, empty, Bool.false_eq_true, ↓reduceIte] using final.allowed.2

/-- The constant array identity and index order are captured once. Each
iteration reads its component from the current store and restores only the
lexical element binder. Writes to other objects remain visible. -/
theorem array_sound {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout} {possibleOutput : Bool}
    {before after : Flow} {index identity : Nat} {array : Integer.ArrayDescriptor}
    {body : Runtime → Option Runtime} {state : Runtime} {reverse : Bool}
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index array.componentBounds)
    (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ current,
      current.Fits inner layout schema (arrayLoopEntry ctx.analysis before index array.componentBounds) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result possibleOutput)
    (fits : state.Fits ctx layout schema before)
    (ready : arrayLoopReady ctx.analysis before index array = true) :
    ∃ result, run (fun current component => iteration layout index body current
        (array.project (current.shared.view layout).integers component)) state
        (Integer.iterationValues reverse array.bounds.lower array.bounds.upper) = some result ∧
      result.Fits ctx layout schema (arrayLoopExit ctx.analysis before after) ∧
      Progress ctx.analysis layout state result possibleOutput := by
  have properties := (arrayLoopReady_iff ctx.analysis before index array).mp ready
  have nonempty := Integer.iterationValues_nonempty (reverse := reverse) properties.1.2
  have widened : state.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩ :=
    ⟨fits.globals, fits.declared, fits.strings,
      ⟨fits.allowed.1, Integer.Analysis.widen_fits fits.allowed.2 fits.declared⟩, fits.effects⟩
  have bodies (component : Int)
      (member : component ∈ Integer.iterationValues reverse array.bounds.lower array.bounds.upper)
      (current : Runtime)
      (fit : current.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩) :
      ∃ result, iteration layout index body current (array.project (current.shared.view layout).integers component) = some result ∧
        result.Fits ctx layout schema ⟨after.path, ctx.analysis.widen before.scalars⟩ ∧
        Progress ctx.analysis layout current result possibleOutput := by
    have inside : array.bounds.Contains component := Integer.iterationValues_contains member
    have contained : array.componentBounds.Contains (array.project (current.shared.view layout).integers component) :=
      fit.declared _ _ (properties.2.2.2.1 component inside)
    apply iteration_sound context localIndex analysis names ?_ fit contained
    intro entered enteredFits
    apply bodySound entered
    simpa only [loopEntry, loopContext, arrayLoopEntry,
      Integer.Interval.contains_nonempty contained, Bool.false_eq_true, ↓reduceIte] using enteredFits
  obtain ⟨result, ran, final, progress⟩ := run_sound bodies widened
  exact ⟨result, ran, by simpa only [nonempty, ↓reduceIte, arrayLoopExit] using final, progress⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Loops
