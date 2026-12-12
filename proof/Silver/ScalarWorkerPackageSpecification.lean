module

public import Silver.ProtectedPhysicalSpecification
public import Silver.ScalarWorkerPackageGlobalAgreement
public import Silver.ProtectedPhysicalSpecificationDomains

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
open Compose Compose.Expressions Occurrence Occurrence.Mixed ConditionNative.Reached ApplicationAdmission ApplicationPackageDeclarations
open ApplicationPackageSourceBridge ApplicationPackageSourceBridge.InterpretedSource
open Packages.ProtectedObjects

def object (workers : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (backing : PackageCompletion.ObjectStorage) (admit : PackageGlobals.BooleanReader) : ObjectReader :=
  fun text state info => (PackageGlobals.read workers reader backing admit text state info).object

theorem integer_equal (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    (backing : PackageCompletion.ObjectStorage) {text : Source} (size : ValidText text) (info : PackageBindings.Metadata) :
    read lib.toPhysicalWorkers reader (object lib.toPhysicalWorkers reader backing booleanInitializerAfter) storage text info =
      Specification.readPackage reader text info := by
  apply equal_of_steps lib reader (object lib.toPhysicalWorkers reader backing booleanInitializerAfter) storage text info
    (Domain text) size (fun _ frame => frame.1)
  · intro state entered
    exact domain_start entered
  · intro state prior following advanced
    exact domain_next size prior advanced
  · intro state prior
    exact congrArg PackageObjectNative.Result.object
      (PackageGlobals.integer_object lib reader backing size state.exports prior.1 state.info)

/-- Both physical value workers run on every original Current prefix. The
comparison retains partial rejected metadata and requires no accepted body,
Main, process arguments, or final application. -/
theorem selected_equal (lib : PhysicalLibrary) (static : BooleanElaboration.Native.SourceImports.Current.Library)
    (known : PackageGlobals.ConditionAgreement lib) (sources : ApplicationUnits.Bundle) (valid : sources.Valid)
    (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) (info : PackageBindings.Metadata) :
    read lib.toPhysicalWorkers static.condition (object lib.toPhysicalWorkers static.condition backing (PackageGlobals.flag lib.toPhysicalWorkers backing))
        storage (sources.prefix .packageSpecification) info =
      Specification.readPackage static.condition (sources.prefix .packageSpecification) info := by
  let file := OriginalFile.packed sources .packageSpecification
  have size : ValidText file.prefixBytes := specification_prefix_valid sources valid .packageSpecification
  apply equal_of_steps lib _ _ _ _ _ (Domain file.prefixBytes) size (fun _ frame => frame.1)
  · intro state entered
    exact domain_start entered
  · intro state prior following advanced
    exact domain_next size prior advanced
  · intro state prior
    have start : file.first ≤ max 1 state.exports.position := by
      change (sources.units .packageSpecification).first ≤ _
      rw [valid.2.1]
      exact Nat.le_max_left _ _
    exact congrArg PackageObjectNative.Result.object (PackageGlobals.selected_object lib static known backing
      (file := file) valid size state.exports prior.1 prior.2 start state.info)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
end
