module

public import Silver.ScalarWorkerPackedMainCalls
public import Silver.ScalarWorkerDeclarationPacked

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed Packages ExpressionFunctions MainWalk ConditionNative.Reached
open ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames

noncomputable def packedDeclares (w : PhysicalWorkers) (sources : ApplicationUnits.Bundle) : PackedDeclarations :=
  fun text state arguments info =>
    (readDeclarations w (closedBody w) (CatalogOperands.fileAt (.packed sources .mainBody) text)
      ⟨state, (importedFacts state).cells⟩ arguments info).control

/-- Both Package_Main_At callbacks use the source prefix and the state from
the native declaration and begin token checks. -/
noncomputable def packedMainCalls (w : PhysicalWorkers) (other : ApplicationPackageMain.Calls)
    (sources : ApplicationUnits.Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : PackageMain.Calls :=
  packedCalls w (packedDeclares w sources) other sources exports info

theorem packed_main_invoke (lib : PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid) {reader : BooleanElaboration.Native.Reader}
    {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (specFrame : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (units : info.units = sources.units) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library) (ambient : ApplicationNative.Locals) :
    PackageMain.invoke (packedMainCalls lib.toPhysicalWorkers other sources specification.exports info)
        ambient sources specification.exports info =
      PackageMain.invoke (MainPhysical.packedCalls other sources specification.exports info) ambient sources specification.exports info := by
  apply packed_main_calls lib _ other valid specified specFrame units typed complete locals prefixReady ambient
  intro arg present
  let file : OriginalFile := .packed sources .mainBody
  have physical : CatalogOperands.fileAt file (textOf sources) = file := ite_eq_left (packedText valid).symm
  refine Eq.trans ?_ (MainPhysical.declared_eq (bodyHelpers other) valid
    (MainPhysical.packedTail other sources specification.exports info) specification.exports info (specificationArgumentAbsent specified) present).symm
  unfold packedDeclares
  rw [physical]
  exact Declaration.packed_read lib (bodyHelpers other) (MainPhysical.packedTail other sources specification.exports info) valid specified specFrame typed complete locals prefixReady present

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
