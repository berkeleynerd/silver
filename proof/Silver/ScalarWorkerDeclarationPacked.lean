module

public import Silver.ScalarWorkerDeclarationReaders
public import Silver.ScalarInitializerPackageMainAccepted

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ConditionNative.Reached
open Packages ApplicationPackages ApplicationPackageMain ApplicationPackageDeclarations ApplicationPackageFrames

attribute [local irreducible] mainStart contextClauses ApplicationPackageFrames.importedFrame argumentAt
  WorkerScanner.readDeclarations MainPhysical.readDeclarations fromHeader closedBody

private theorem argumentFrame_eq (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) :
    argumentFrame (DeclarationLibraries.model other) sources exports info =
      (if packageArguments other sources info then argumentAt (textOf sources) (packageHeader other sources exports info)
       else packageHeader other sources exports info) := rfl

attribute [local irreducible] argumentFrame packageHeader DeclarationLibraries.model

/-- Package_Main_At calls the declaration reader on the actual imported
specification frame or its written argument successor. Both share the
original pool prefix and completed package metadata. -/
theorem packed_read (lib : PhysicalLibrary) (other : ApplicationPackageMain.Calls)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (framed : ReaderFrame (textOf sources) specification.exports) {info : PackageBindings.Metadata}
    (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = []) (prefixReady : PackageNative.PrefixFacts info prior library)
    (present : (argumentFrame (DeclarationLibraries.model other) sources specification.exports info).position ≠ 0) :
    let file := OriginalFile.packed sources .mainBody
    let helpers := DeclarationLibraries.model other
    let arg := argumentFrame helpers sources specification.exports info
    (WorkerScanner.readDeclarations lib.toPhysicalWorkers (closedBody lib.toPhysicalWorkers) file
      ⟨arg, (importedFacts arg).cells⟩ (contextClauses helpers sources info).argumentsWith info).control =
        (packageDeclarations other sources specification.exports info).control := by
  let file := OriginalFile.packed sources .mainBody
  let h := packageHeader other sources specification.exports info
  let flag := packageArguments other sources info
  let s : MainWalk.Cursor := ⟨h, importedFacts h, prior, .empty⟩
  let helpers := DeclarationLibraries.model other
  let arg := argumentFrame helpers sources specification.exports info
  have bytes : file.prefixBytes = textOf sources := packedText valid
  have chosenEq : arg = (if flag then argumentAt file.prefixBytes h else h) :=
    (argumentFrame_eq other sources specification.exports info).trans
      (congrArg (fun text => if flag then argumentAt text h else h) bytes.symm)
  have chosen : (if flag then argumentAt file.prefixBytes h else h).position ≠ 0 := by rw [← chosenEq]; exact present
  have positive : h.position ≠ 0 := headerPositive (text := file.prefixBytes) (s := h) (arguments := flag) chosen
  have spec := readSpecification_exec reader (sources.prefix .packageSpecification) {units := sources.units}
  rw [specified] at spec
  have domain := headerDomain other valid spec framed typed complete
  have copied := headerCopy (other := other) (sources := sources) (exports := specification.exports) (info := info) positive
  have seed := headerStored (file := file) copied domain (ApplicationPackageRoutineClosedFrames.specification_tables (reader := reader) rfl rfl spec)
    (RuntimeArraySeed.specification_seed spec).arrays
  have full : info.completed = info.routines.length := (of_decide_eq_true (Bool.and_eq_true_iff.mp complete).2).2
  have legal : Expressions.ValidText file.prefixBytes := bytes ▸ textOf_valid valid
  have workers := originalReaders lib (file := file) (info := info) valid legal (Nat.le_of_eq full) typed (completed_function_writes complete)
  have phy := afterHeader (lib := lib) (body := closedBody lib.toPhysicalWorkers) (file := file) (s := s) (info := info)
    (stores := freshStores (publicValues specification.exports)) valid legal (info.stateSchema_valid typed (Bool.and_eq_true_iff.mp complete).1)
    workers flag seed.1 prefixReady.valid ScalarProcedures.Environment.empty_valid
    (fun _ => importedFrame domain locals prefixReady.slots prefixReady.length (Nat.le_of_eq full)
      (headerStart other sources specification.exports info positive) (headerOrigins other sources specification.exports info complete))
    (fun _ => importedFits _ _ seed.2) (fun _ _ _ => (by decide : (Integer.Interval.singleton 0).Bounded)) chosen
  have canonical := fromHeader_readDeclarations file info (Cursor.state s) flag chosen
  change (WorkerScanner.readDeclarations _ _ file ⟨arg, (importedFacts arg).cells⟩ flag info).control =
    (fromHeader file info.stateSchema .empty {} info flag (Cursor.state s)).control
  rw [chosenEq]
  exact congrArg (fun result : State => result.control) (phy.trans canonical.symm)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
