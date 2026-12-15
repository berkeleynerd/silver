module

public import Silver.PackageBindingsCompletionFacts
public import Silver.ScalarWorkerDeclarationReaders
public import Silver.ScalarInitializerPackageMainAccepted

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ConditionNative.Reached
open Packages ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames

attribute [local irreducible] mainStart contextClauses ApplicationPackageFrames.importedFrame argumentAt
  WorkerScanner.readDeclarations MainPhysical.readDeclarations fromHeader closedBody

attribute [local irreducible] PackageMain.argumentFrame packageHeader DeclarationLibraries.model

/-- Package_Main_At calls the declaration reader on the actual imported
specification frame or its written argument successor. Both share the
original pool prefix and completed package metadata. -/
theorem packed_read (lib : PhysicalLibrary) (other : ApplicationPackageMain.Calls) (body : Tail)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (framed : ReaderFrame (textOf sources) specification.exports) {info : PackageBindings.Metadata}
    (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = []) (prefixReady : PackageNative.PrefixFacts info prior library)
    (present : (PackageMain.argumentFrame (physicalPackageCalls other sources body) sources specification.exports info).position ≠ 0) :
    let file := OriginalFile.packed sources .mainBody
    let arg := PackageMain.argumentFrame (physicalPackageCalls other sources body) sources specification.exports info
    (WorkerScanner.readDeclarations lib.toPhysicalWorkers (closedBody lib.toPhysicalWorkers) file
      ⟨arg, (importedFacts arg).cells⟩ (decide (arg.dynamicFirst ≠ 0)) info).control =
        (packageDeclarations other sources specification.exports info).control := by
  let file := OriginalFile.packed sources .mainBody
  let h := packageHeader other sources specification.exports info
  let flag := packageArguments other sources specification.exports info
  let s : MainWalk.Cursor := ⟨h, importedFacts h, prior, .empty⟩
  let arg := PackageMain.argumentFrame (physicalPackageCalls other sources body) sources specification.exports info
  have bytes : file.prefixBytes = textOf sources := packedText valid
  have chosenEq : arg = (if flag then argumentAt file.prefixBytes h else h) :=
    (packageArgumentFrame_eq other sources body specification.exports info).trans
      (congrArg (fun text => if flag then argumentAt text h else h) bytes.symm)
  have chosen : (if flag then argumentAt file.prefixBytes h else h).position ≠ 0 := by rw [← chosenEq]; exact present
  have positive : h.position ≠ 0 := headerPositive (text := file.prefixBytes) (s := h) (arguments := flag) chosen
  have spec := readSpecification_exec reader (sources.prefix .packageSpecification) {units := sources.units}
  rw [specified] at spec
  have domain := headerDomain other valid spec framed typed complete
  have copied := headerCopy (other := other) (sources := sources) (exports := specification.exports) (info := info) positive
  have seed := headerStored (file := file) copied domain (ApplicationPackageRoutineClosedFrames.specification_tables (reader := reader) rfl rfl spec)
    (RuntimeArraySeed.specification_seed spec).arrays
  have full : info.completed = info.routines.length := PackageBindings.completeMetadata_count complete
  have legal : Expressions.ValidText file.prefixBytes := bytes ▸ textOf_valid valid
  have workers := originalReaders lib (file := file) (info := info) valid legal (Nat.le_of_eq full) typed (completed_function_writes complete)
  have phy := afterHeader (lib := lib) (body := closedBody lib.toPhysicalWorkers) (file := file) (s := s) (info := info)
    (stores := freshStores (publicValues specification.exports)) valid legal (info.stateSchema_valid typed (PackageBindings.completeMetadata_valid complete))
    workers flag seed.1 prefixReady.valid ScalarProcedures.LocalTable.empty_valid
    (fun _ => importedFrame domain locals prefixReady.slots prefixReady.length (Nat.le_of_eq full)
      (headerStart other sources specification.exports info positive) (headerOrigins other sources specification.exports info complete))
    (fun _ => importedFits _ _ seed.2) (fun _ _ _ => (by decide : (Integer.Interval.singleton 0).Bounded)) chosen
  have canonical := fromHeader_readDeclarations file info (Cursor.state s) flag chosen
  dsimp only
  rw [packageArgumentFlag_eq other sources body specification.exports info (specificationArgumentAbsent specified)]
  change (WorkerScanner.readDeclarations _ _ file ⟨arg, (importedFacts arg).cells⟩ flag info).control =
    (fromHeader file info.stateSchema .empty {} info flag (Cursor.state s)).control
  rw [chosenEq]
  exact congrArg (fun result : State => result.control) (phy.trans canonical.symm)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
