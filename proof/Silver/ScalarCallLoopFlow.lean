module

public import Silver.ScalarCallLoopExecution

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Loops
open Predicate Packages Statements

/-- The two concrete bounds have already been evaluated in the incoming
state. Body analysis widens mutable cells; neither a prior iteration nor a
body guard can change the captured bounds or export an outer-index refinement. -/
theorem counted_sound {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout}
    {before after : Flow} {index identity : Nat} {lower upper : Integer.Interval}
    {body : Runtime → Option Runtime} {state : Runtime} {a b : Int} {reverse : Bool}
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index (Integer.loopBounds lower upper))
    (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ current,
      current.Fits inner layout schema (loopEntry ctx.analysis before index (Integer.loopBounds lower upper)) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result)
    (fits : state.Fits ctx layout schema before)
    (low : lower.Contains a) (high : upper.Contains b) :
    ∃ result, run (iteration layout index body) state (Integer.iterationValues reverse a b) = some result ∧
      result.Fits ctx layout schema (loopExit ctx.analysis before after lower upper) ∧
      Progress ctx.analysis layout state result := by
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

/-- A constant-array iterable supplies a nonempty finite sequence whose
components all lie in its declared domain. Its original array identity and
element values are captured outside the body fold. -/
theorem array_sound {ctx inner : ParseContext} {schema : StateSchema} {layout : FrameLayout}
    {before after : Flow} {index identity : Nat} {components : Integer.Interval}
    {body : Runtime → Option Runtime} {state : Runtime} {values : List Int}
    (context : layout.Context schema ctx.analysis)
    (localIndex : layout.integers index = .local identity)
    (analysis : inner.analysis = ctx.analysis.withIndex index components)
    (names : inner.names.shape = ctx.names.shape)
    (bodySound : ∀ current,
      current.Fits inner layout schema (arrayLoopEntry ctx.analysis before index components) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result)
    (fits : state.Fits ctx layout schema before)
    (nonempty : values ≠ []) (contained : ∀ value ∈ values, components.Contains value) :
    ∃ result, run (iteration layout index body) state values = some result ∧
      result.Fits ctx layout schema (arrayLoopExit ctx.analysis before after) ∧
      Progress ctx.analysis layout state result := by
  have widened : state.Fits ctx layout schema ⟨before.path, ctx.analysis.widen before.scalars⟩ :=
    ⟨fits.globals, fits.declared, fits.strings,
      ⟨fits.allowed.1, Integer.Analysis.widen_fits fits.allowed.2 fits.declared⟩, fits.effects⟩
  have body value (member : value ∈ values) : ∀ current,
      current.Fits inner layout schema (loopEntry ctx.analysis before index components) →
      ∃ result, body current = some result ∧ result.Fits inner layout schema after ∧
        Progress inner.analysis layout current result := by
    intro current fit
    apply bodySound current
    simpa only [loopEntry, loopContext, arrayLoopEntry,
      Integer.Interval.contains_nonempty (contained value member), Bool.false_eq_true, ↓reduceIte] using fit
  obtain ⟨result, ran, final, progress⟩ := run_sound
    (fun value member current fit => iteration_sound context localIndex analysis names (body value member)
      fit (contained value member)) widened
  exact ⟨result, ran, by simpa only [nonempty, ↓reduceIte, arrayLoopExit] using final, progress⟩

end Silver.ScalarFunctions.Occurrence.Mixed.Loops
