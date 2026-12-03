module

public import Silver.ScalarWorkerPackageGlobalAgreement
public import Silver.ScalarInitializerPackedNativeCalls

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
open Compose Compose.Expressions Occurrence Occurrence.Mixed ConditionNative.Reached ApplicationAdmission ApplicationPackageDeclarations
open ApplicationPackageSourceBridge ApplicationPackageSourceBridge.InterpretedSource

abbrev ObjectReader := Source → ParserState → PackageBindings.Metadata → ObjectResult

def calls (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader) : SpecificationCalls :=
  {modelSpecificationCalls reader with subtype := StaticHeaders.subtype w, object := fun text frame info _ => object text frame info}

/-- Run the specification's actual out-parameter procedure with the chosen
global Object call at its only object declaration branch. -/
def read (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader) (storage : WrapperStorage)
    (text : Source) (info : PackageBindings.Metadata) : ApplicationAdmission.SpecificationResult :=
  returnedValue (fun result => SpecificationNative.body.Exec (SpecificationNative.functions (calls w reader object))
    {storage.procedures with signature := readSignature} storage.specificationBacking
    (SpecificationNative.inputLocals storage.specification text info)
    (fun after => result = SpecificationNative.projectResult after)) ⟨info, invalidState⟩

attribute [local irreducible] objectStep tokenAfter readSignature subtypeDeclarationAt StaticHeaders.subtype

private theorem step (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (text : Source) (state : SpecificationState)
    (bounds : StaticHeaders.subtype w text state.exports false = subtypeDeclarationAt text state.exports false)
    (same : object text state.exports state.info = objectStep (modelObjectCalls reader) text state.exports state.info false) :
    specificationStep (calls w reader object) text state = specificationStep (modelSpecificationCalls reader) text state := by
  let original := modelSpecificationCalls reader
  have objectStepEq : specificationObject (calls w reader object) text state = specificationObject original text state :=
    congrArg (fun out => specificationObject {original with object := fun _ _ _ _ => out} text state) same
  have subtypeStepEq : specificationSubtype (calls w reader object) text state = specificationSubtype original text state := by
    unfold specificationSubtype
    rw [show (calls w reader object).subtype text state.exports false = original.subtype text state.exports false from bounds]
    rfl
  let selected (sub objectStep : SpecificationStep) : SpecificationStep :=
    if tokenAfter text state.exports.position (.word "end") ≠ 0 then .ready state else
    if tokenAfter text state.exports.position (.word "function") ≠ 0 ∨
        tokenAfter text state.exports.position (.word "procedure") ≠ 0 then specificationRoutine original text state
    else if state.info.exports.length = PackageBindings.maxExports then .returned (rejectedSpecification state.info)
    else if tokenAfter text state.exports.position (.word "subtype") ≠ 0 then sub
    else objectStep
  change selected (specificationSubtype (calls w reader object) text state) (specificationObject (calls w reader object) text state) =
    selected (specificationSubtype original text state) (specificationObject original text state)
  rw [subtypeStepEq, objectStepEq]

/-- Replay also the last failing iteration. The domain is carried through
every original prefix, before the existence of any successful program. -/
theorem equal_of_steps (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader) (object : ObjectReader)
    (storage : WrapperStorage) (text : Source) (info : PackageBindings.Metadata) (domain : SpecificationState → Prop)
    (size : ValidText text) (framed : ∀ state, domain state → ReaderFrame text state.exports)
    (entry : ∀ state, specificationStart (modelSpecificationCalls reader) text info = .loop state → domain state)
    (next : ∀ state, domain state → ∀ following,
      specificationStep (modelSpecificationCalls reader) text state = .next following → domain following)
    (same : ∀ state, domain state →
      object text state.exports state.info = objectStep (modelObjectCalls reader) text state.exports state.info false) :
    read lib.toPhysicalWorkers reader object storage text info = readSpecification reader text info := by
  have atStep (state : SpecificationState) (known : domain state) :=
    step lib.toPhysicalWorkers reader object text state (StaticHeaders.subtype_eq lib size
      (framed state known).native.base.2.2.2.2.2.1 (framed state known).native.base.arrays.1) (same state known)
  have loop {state exit} (run : SpecificationLoop (modelSpecificationCalls reader) text state exit)
      (known : domain state) : SpecificationLoop (calls lib.toPhysicalWorkers reader object) text state exit := by
    induction run with
    | returned original => exact .returned ((atStep _ known).trans original)
    | ready original => exact .ready ((atStep _ known).trans original)
    | next original _ ih =>
      exact .next ((atStep _ known).trans original) (ih (next _ known _ original))
  let actual := calls lib.toPhysicalWorkers reader object
  let original := modelSpecificationCalls reader
  have exec : SpecificationExec actual text info (readSpecification reader text info) := by
    have standard : SpecificationExec original text info (readSpecification reader text info) :=
      readSpecification_exec reader text info
    unfold SpecificationExec at standard ⊢
    rw [show specificationStart actual text info = specificationStart original text info from rfl]
    cases start : specificationStart original text info with
    | returned value =>
      rw [start] at standard
      exact standard
    | loop state =>
      rw [start] at standard
      obtain ⟨exit, steps, ending⟩ := standard
      refine ⟨exit, loop steps (entry state start), ?_⟩
      cases exit <;> exact ending
  apply returnedValue_eq
  intro result
  rw [SpecificationNative.exec_iff]
  change SpecificationExec actual text info result ↔ _
  exact ⟨fun observed => observed.unique exec, fun eq => eq ▸ exec⟩

def object (workers : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (backing : PackageCompletion.ObjectStorage) (admit : PackageGlobals.BooleanReader) : ObjectReader :=
  fun text state info => (PackageGlobals.read workers reader backing admit text state info).object

theorem integer_equal (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    (backing : PackageCompletion.ObjectStorage) {text : Source} (size : ValidText text) (info : PackageBindings.Metadata) :
    read lib.toPhysicalWorkers reader (object lib.toPhysicalWorkers reader backing booleanInitializerAfter) storage text info =
      readSpecification reader text info := by
  apply equal_of_steps lib reader (object lib.toPhysicalWorkers reader backing booleanInitializerAfter) storage text info
    (fun state => ReaderFrame text state.exports) size (fun _ frame => frame)
  · intro state entered
    have framed := specification_start_framed reader text info
    rw [entered] at framed
    exact framed
  · intro state framed following advanced
    have kept := specification_step_framed reader size state framed
    rw [advanced] at kept
    exact kept
  · intro state framed
    exact congrArg PackageObjectNative.Result.object
      (PackageGlobals.integer_object lib reader backing size state.exports framed state.info)

/-- The physical specification interpreter executes both value workers on
each original prefix. A later rejecting declaration is included by the loop. -/
theorem selected_equal (lib : PhysicalLibrary) (static : BooleanElaboration.Native.SourceImports.Current.Library)
    (known : PackageGlobals.ConditionAgreement lib) (sources : ApplicationUnits.Bundle) (valid : sources.Valid)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) (info : PackageBindings.Metadata) :
    read lib.toPhysicalWorkers static.condition (object lib.toPhysicalWorkers static.condition backing (PackageGlobals.flag lib.toPhysicalWorkers backing))
        storage (sources.prefix .packageSpecification) info =
      readSpecification static.condition (sources.prefix .packageSpecification) info := by
  let file := OriginalFile.packed sources .packageSpecification
  have size : ValidText file.prefixBytes := specification_prefix_valid sources valid .packageSpecification
  apply equal_of_steps lib _ _ _ _ _ (fun state => ReaderFrame file.prefixBytes state.exports ∧
    PackageNoCalls.GlobalScope file.prefixBytes state.exports) size (fun _ frame => frame.1)
  · intro state entered
    change specificationStart (modelSpecificationCalls static.condition) file.prefixBytes info = .loop state at entered
    have framed := specification_start_framed static.condition file.prefixBytes info
    rw [entered] at framed
    exact ⟨framed, PackageNoCalls.specification_scope_start entered⟩
  · intro state prior following advanced
    change specificationStep (modelSpecificationCalls static.condition) file.prefixBytes state = .next following at advanced
    have framed := specification_step_framed static.condition size state prior.1
    rw [advanced] at framed
    exact ⟨framed, prior.2.specification_next size prior.1 advanced⟩
  · intro state prior
    have start : file.first ≤ max 1 state.exports.position := by
      change (sources.units .packageSpecification).first ≤ _
      rw [valid.2.1]
      exact Nat.le_max_left _ _
    exact congrArg PackageObjectNative.Result.object (PackageGlobals.selected_object lib static known backing
      (file := file) valid size state.exports prior.1 prior.2 start state.info)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
end
