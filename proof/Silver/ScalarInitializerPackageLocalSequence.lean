module

public import Silver.ScalarInitializerPackageLocalStep
public import Silver.ScalarInitializerPackageLocalArrays
public import Silver.ScalarInitializerPackageLocalSource
public import Silver.ApplicationPackageSourceEffects

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Occurrence.Mixed Compose Predicate Packages ExpressionFunctions PackageStored
open PackageObjectNative ApplicationPackageRoutineClosedFrames PackageNative ApplicationPackageBodies

attribute [local irreducible] PackageBindings.stateUnion PackageBindings.Metadata.effectCells

/-- The original local loop supplies an ordered, checked declaration list.
Every row and nested actual uses the same completed prefix, and every read
is included in the final native read mask. -/
theorem locals_sequence {file : OriginalFile} {bound ctx catalog prior c h state final}
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (valid : file.Valid) (extent : file.prefixBytes.length ≤ bound) (path : ctx.path = entryContext)
    (library : catalog.library = h.signature.info) (role : catalog.role = .packageRoutine)
    (safe : prior.Valid ctx.schema) (summaries : prior.StoredReads h.signature.info)
    (capacity : h.signature.info.states.length ≤ PackageBindings.maxStates)
    (objects : ∀ frame, (⟨(c.object file.prefixBytes frame h.signature.info true catalog).result,
      (c.object file.prefixBytes frame h.signature.info true catalog).reads⟩ : PackageObjectNative.Result) =
      run (calls file reader cells) file.prefixBytes frame h.signature.info true catalog)
    (source : LocalsAt c file.prefixBytes h catalog state final)
    (before : Facts) (start : file.first ≤ state.frame.position)
    (position : state.frame.position ≤ file.prefixBytes.length + 1)
    (stored : LocalState bound h.signature.info ctx state.frame before)
    (known : SameDeclarations (CatalogDeclarations.lookup catalog state.frame.arrayNames.types)
      (prior.bodies (initialState ctx.schema)))
    (globals : ∀ i, 0 < i → i ≤ h.signature.info.states.length →
      (h.signature.info.stateAt i).name.first < state.frame.position) :
    ∃ rows after,
      Formed ctx before rows ∧ checkDeclarations ctx before rows = some after ∧
      LocalState bound h.signature.info ctx final.frame after ∧
      final.frame.position ≤ file.prefixBytes.length + 1 ∧
      (∀ d ∈ rows, d.site.unit = file.kind ∧ state.frame.position - (file.first - 1) ≤ d.site.span.first) ∧
      (∀ d ∈ rows, d.PackageShape prior) ∧
      (∀ cell ∈ packageInitializerReads prior rows, cell ∈ h.signature.info.effectCells final.reads) ∧
      (∀ cell ∈ h.signature.info.effectCells state.reads, cell ∈ h.signature.info.effectCells final.reads) := by
  induction source generalizing before with
  | done state opening =>
    exact ⟨[], before, trivial, rfl, stored, position, by simp, by simp,
      by simp [packageInitializerReads], fun _ member => member⟩
  | step state final opening fresh advances tail ih =>
    let object := c.object file.prefixBytes state.frame h.signature.info true catalog
    let next : InitializationFrame := {state with
      frame := object.result.frame
      reads := PackageBindings.stateUnion state.reads object.reads}
    have objectResult := congrArg PackageObjectNative.Result.object (objects state.frame)
    have objectReads := congrArg PackageObjectNative.Result.reads (objects state.frame)
    change object.result = (run (calls file reader cells) file.prefixBytes state.frame h.signature.info true catalog).object at objectResult
    change object.reads = (run (calls file reader cells) file.prefixBytes state.frame h.signature.info true catalog).reads at objectReads
    have live : (run (calls file reader cells) file.prefixBytes state.frame h.signature.info true catalog).object.frame.position ≠ 0 := by
      rw [← objectResult]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances)
    obtain ⟨_, bounded, d, a, site, form, admitted, shape, kept, effects⟩ :=
      local_step reader cells valid start position extent stored path library role known safe summaries capacity globals live
    rw [← objectResult] at bounded site kept
    rw [← objectReads] at effects
    have arrays := local_run_arrays reader rfl live
    rw [← objectResult] at arrays
    have knownNext : SameDeclarations (CatalogDeclarations.lookup catalog next.frame.arrayNames.types)
        (prior.bodies (initialState ctx.schema)) := by
      change SameDeclarations (CatalogDeclarations.lookup catalog object.result.frame.arrayNames.types) _
      rw [arrays]
      exact known
    obtain ⟨rows, after, formed, checked, finalStored, finalBound, ordered, shapes, covered, accumulated⟩ :=
      ih (d.next ctx before a) (Nat.le_trans start (Nat.le_of_lt advances)) bounded kept knownNext
        (fun i positive active => Nat.lt_trans (globals i positive active) advances)
    have firstUnit : d.site.unit = file.kind := by rw [site]; rfl
    have firstStart : d.site.span.first = state.frame.position - (file.first - 1) := by rw [site]; rfl
    have firstEnd : d.site.span.after = next.frame.position - (file.first - 1) := by rw [site]; rfl
    refine ⟨d :: rows, after, ?_, ?_, finalStored, finalBound, ?_, ?_, ?_, ?_⟩
    · refine ⟨form, ?_, ?_⟩
      · intro other member
        have orderedRow := ordered other member
        exact ⟨firstUnit.trans orderedRow.1.symm, firstEnd ▸ orderedRow.2⟩
      · intro b success
        have same : a = b := Option.some.inj (admitted.symm.trans success)
        cases same
        exact formed
    · simp only [checkDeclarations, admitted, Option.bind_some]
      exact checked
    · intro row member
      rcases List.mem_cons.mp member with same | later
      · subst row
        exact ⟨firstUnit, firstStart ▸ Nat.le_refl _⟩
      · have nextRow := ordered row later
        exact ⟨nextRow.1, Nat.le_trans (Nat.sub_le_sub_right (Nat.le_of_lt advances) _) nextRow.2⟩
    · intro row member
      rcases List.mem_cons.mp member with same | later
      · subst row; exact shape
      · exact shapes row later
    · intro cell member
      change cell ∈ d.packageReads prior ++ packageInitializerReads prior rows at member
      rcases List.mem_append.mp member with first | rest
      · exact accumulated cell (ApplicationPackageSourceEffects.union_right capacity state.reads object.reads cell (effects cell first))
      · exact covered cell rest
    · intro cell member
      exact accumulated cell (ApplicationPackageSourceEffects.union_left capacity state.reads object.reads cell member)

end Silver.ScalarFunctions.Initializers.PackagePhysical
