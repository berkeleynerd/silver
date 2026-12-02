module

public import Silver.ScalarInitializerTextSiteBounds
public import Silver.ScalarInitializerMainDeclarationPath

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence Packages

/-- Executable assignments replace the bytes of an already constrained Ada
object. The bounds of every slot are those established by its declaration. -/
def TextStore.withValues (allocated : TextStore) (values : Bindings.Values) : TextStore :=
  fun i => ⟨values i, (allocated i).bounds⟩

/-- The same physical objects remain usable whenever the reached runtime
values fit the binding environment. This preserves both endpoints of null
objects, even when their modeled null bounds have a different origin. -/
theorem HeaderTextFrame.withValues {names allocated initial} (frame : HeaderTextFrame names allocated initial)
    (state : State) (input : state.input = initial.input) (values : Bindings.Fits names.shape state.input state.values) :
    HeaderTextFrame names (allocated.withValues state.values) state := by
  have current : Bindings.Fits (TextNames.ofBindings names).shape state.input state.values := by
    rw [(TextNames.ofBindings_describes frame.metadata).shape_eq]
    exact values
  constructor
  · exact frame.count
  · exact frame.metadata
  · intro i cell found
    have shape : (TextNames.ofBindings names).shape i = some ⟨cell.domain.lengthBound, cell.mutable⟩ := by
      simp only [TextNames.shape, found, Option.map_some]
    have original := frame.fits i cell found
    have prior := frame.fits.shape i _ shape
    have now := current i _ shape
    have size : (state.values i).length = (allocated i).bounds.length := by
      rw [input] at now
      exact now.1.trans (prior.1.symm.trans original.1.length)
    refine ⟨⟨now.2, size, original.1.bounds⟩, ?_⟩
    cases domain : cell.domain with
    | fixed b => simpa only [domain, TextStore.withValues] using original.2
    | argument => simpa only [domain, TextDomain.lengthBound, Bindings.Bound.length, TextStore.withValues] using now.1
  · intro i cell found dynamic
    change (allocated i).bounds.NullEquivalent _
    rw [input]
    exact frame.origins i cell found dynamic
  · intro i
    rfl

namespace MainPhysical
open MainWalk

/-- Use the actual post-elaboration store of the retained declaration
walk as the body's backing store. Every invocation can start with arbitrary
endpoints in the unallocated header and supplies its own input bytes. -/
theorem SelectedDeclarations.bodyTextFrame {file schema globals bits library header arguments option final rows checks}
    (selected : SelectedDeclarations file schema globals bits library header arguments option final rows checks)
    (schemaValid : schema.Valid) (raw : Arguments.Runtime.Arguments) {before : Stores}
    (fits : header.facts.Fits (sourceMainInputs schema option raw) before)
    (empty : header.facts.texts = fun _ => none) (backing : BoundsStore) :
    let args := sourceMainInputs schema option raw
    let first : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
    ∃ after, executeDeclarations args first rows = some after ∧
      ∀ state : ScalarFunctions.State, state.input = args.input → Bindings.Fits final.parser.names.shape state.input state.values →
        HeaderTextFrame final.parser.names (after.texts.withValues state.values) state := by
  let args := sourceMainInputs schema option raw
  let first : Stores := {before with texts := fun i => ⟨(before.texts i).bytes, backing i⟩}
  have startFit : header.facts.Fits args first :=
    {fits with texts := by rw [empty]; intro _ _ absent; cases absent}
  have unallocated : header.facts.texts.DynamicBounds args.input first.texts := by
    rw [empty]; intro _ _ absent; cases absent
  have beginAt := selected.replay raw startFit
  obtain ⟨after, ran, reached, _, trace⟩ := beginAt.objects.execution
  have prefixRows := beginAt.objects.prefixAtBegin.texts
  have dynamic := trace.dynamicBounds (sourceMainInputs_fit schemaValid globals bits option raw) beginAt.objects.formed startFit unallocated
  let entry : ScalarFunctions.State := ⟨fun i => (after.texts i).bytes, args.input, args.valid, after.frame.integers, after.frame.booleans⟩
  have textFrame : HeaderTextFrame final.parser.names after.texts entry :=
    ⟨prefixRows.count, prefixRows.metadata, prefixRows.names ▸ reached.texts, prefixRows.names ▸ dynamic, fun _ => rfl⟩
  exact ⟨after, ran, fun state same values => textFrame.withValues state same values⟩

end MainPhysical
end Silver.ScalarFunctions.Initializers
