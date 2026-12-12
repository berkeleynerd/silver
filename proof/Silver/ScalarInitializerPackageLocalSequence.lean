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

def nextLocalFrame (c : OrdinaryCalls) (file : OriginalFile) (h : PackageHeader)
    (catalog : Visibility.Catalog) (state : InitializationFrame) : InitializationFrame :=
  let object := c.object file.prefixBytes state.frame h.signature.info true catalog
  {state with frame := object.result.frame, reads := PackageBindings.stateUnion state.reads object.reads}

/-- Each positive local iteration retains its actual declaration and the
abstract state used to interpret the next RHS, ending at the original begin. -/
inductive LocalDeclarations (file : OriginalFile) (bound : Nat) (c : OrdinaryCalls) (h : PackageHeader)
    (catalog : Visibility.Catalog) (prior : Prefix) (ctx : EntryContext) :
    InitializationFrame → Facts → List Declaration → InitializationFrame → Prop
  | done {s before} (opening : c.primitives.takeToken file.prefixBytes s.frame.position (.word "begin") ≠ 0) :
      LocalDeclarations file bound c h catalog prior ctx s before [] s
  | step {s before d} {a : d.target.Abstract} {rest final}
      (unopened : c.primitives.takeToken file.prefixBytes s.frame.position (.word "begin") = 0)
      (parsed : ∃ reader cells, readLocalDeclaration file reader cells bound h.signature.info ctx before catalog prior s.frame
        (nextLocalFrame c file h catalog s).frame.position = some d)
      (admitted : d.admit ctx before = some a)
      (later : LocalDeclarations file bound c h catalog prior ctx (nextLocalFrame c file h catalog s)
        (d.next ctx before a) rest final) :
      LocalDeclarations file bound c h catalog prior ctx s before (d :: rest) final

theorem LocalDeclarations.unique {file bound c h catalog prior ctx s before rows final rows' final'}
    (one : LocalDeclarations file bound c h catalog prior ctx s before rows final)
    (two : LocalDeclarations file bound c h catalog prior ctx s before rows' final') :
    rows = rows' ∧ final = final' := by
  induction one generalizing rows' final' with
  | done opening =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | step unopened => exact False.elim (opening unopened)
  | step unopened parsed admitted _ ih =>
    cases two with
    | done opening => exact False.elim (opening unopened)
    | step _ other otherAdmitted rest =>
      obtain ⟨r, pool, read⟩ := parsed
      obtain ⟨r', pool', otherRead⟩ := other
      have same := Option.some.inj (read.symm.trans ((readLocalDeclaration_callbacks
        (reader := r) (cells := pool) (other := r') (otherCells := pool')).trans otherRead))
      cases same
      cases Option.some.inj (admitted.symm.trans otherAdmitted)
      obtain ⟨rowsEqual, finalEqual⟩ := ih rest
      exact ⟨congrArg (List.cons _) rowsEqual, finalEqual⟩

/-- The original local loop supplies an ordered, checked declaration list.
Every row and nested actual uses the same completed prefix, and every read
is included in the final native read mask. -/
theorem locals_sequence {file : OriginalFile} {bound ctx catalog prior c h state final}
    (reader : BooleanElaboration.Native.Reader) (cells : ArrayBindings.InitializerCells.Storage)
    (valid : file.Valid) (extent : file.prefixBytes.length ≤ bound) (path : ctx.path = entryContext)
    (library : catalog.library = h.signature.info) (role : catalog.role = .packageRoutine ∨ catalog.role = .protectedAction)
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
      LocalDeclarations file bound c h catalog prior ctx state before rows final ∧
      Formed ctx before rows ∧ checkDeclarations ctx before rows = some after ∧
      LocalState bound h.signature.info ctx final.frame after ∧
      final.frame.position ≤ file.prefixBytes.length + 1 ∧
      (∀ d ∈ rows, d.site.unit = file.kind ∧ state.frame.position - (file.first - 1) ≤ d.site.span.first) ∧
      (∀ d ∈ rows, d.PackageShape prior) ∧
      (∀ cell ∈ packageInitializerReads prior rows, cell ∈ h.signature.info.effectCells final.reads) ∧
      (∀ cell ∈ h.signature.info.effectCells state.reads, cell ∈ h.signature.info.effectCells final.reads) ∧
      final.frame.directCallees = packageInitializerCallees state.frame.directCallees rows := by
  induction source generalizing before with
  | done state opening =>
    exact ⟨[], before, .done opening, trivial, rfl, stored, position, by simp, by simp,
      by simp [packageInitializerReads], fun _ member => member, rfl⟩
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
    obtain ⟨_, bounded, d, a, parsed, site, form, admitted, shape, kept, effects, callees⟩ :=
      local_step reader cells valid start position extent stored path library role known safe summaries capacity globals live
    rw [← objectResult] at bounded parsed site kept callees
    rw [← objectReads] at effects
    have arrays := local_run_arrays reader rfl live
    rw [← objectResult] at arrays
    have knownNext : SameDeclarations (CatalogDeclarations.lookup catalog next.frame.arrayNames.types)
        (prior.bodies (initialState ctx.schema)) := by
      change SameDeclarations (CatalogDeclarations.lookup catalog object.result.frame.arrayNames.types) _
      rw [arrays]
      exact known
    obtain ⟨rows, after, originals, formed, checked, finalStored, finalBound, ordered, shapes, covered, accumulated, laterCallees⟩ :=
      ih (d.next ctx before a) (Nat.le_trans start (Nat.le_of_lt advances)) bounded kept knownNext
        (fun i positive active => Nat.lt_trans (globals i positive active) advances)
    have firstUnit : d.site.unit = file.kind := by rw [site]; rfl
    have firstStart : d.site.span.first = state.frame.position - (file.first - 1) := by rw [site]; rfl
    have firstEnd : d.site.span.after = next.frame.position - (file.first - 1) := by rw [site]; rfl
    refine ⟨d :: rows, after, .step opening ⟨reader, cells, parsed⟩ admitted originals, ?_, ?_, finalStored, finalBound, ?_, ?_, ?_, ?_, ?_⟩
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
    · change final.frame.directCallees = packageInitializerCallees object.result.frame.directCallees rows at laterCallees
      simpa only [packageInitializerCallees, List.foldl_cons, callees] using laterCallees

end Silver.ScalarFunctions.Initializers.PackagePhysical
