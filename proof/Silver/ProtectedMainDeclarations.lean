module

public import Silver.ProtectedApplicationExports
public import Silver.ScalarInitializerMainPackage

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.CurrentMain
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed MainWalk ExpressionFunctions
open ApplicationPackageMain ApplicationPackageFrames ApplicationPackageDeclarations ApplicationPackageRoutineClosedFrames
open ProtectedObjects

/-- Main imports the actual Current specification's structural export facts.
No equality to the earlier specification reader is required. -/
theorem headerDomain (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle}
    (valid : sources.Valid) {exports : ParserState} (known : Specification.Exports exports)
    (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true) :
    DeclarationEntry (OriginalFile.packed sources .mainBody).prefixBytes (packageHeader other sources exports info) := by
  rw [packedText valid]
  exact imported_entry framed (imported_header_domain typed complete).2.1 known.toValues known.toTables _

attribute [local irreducible] fromHeader packageHeader packageArguments DeclarationLibraries.model

/-- The original Main declaration scanner extends the supplied completed
callable prefix from either Current specification route. -/
theorem selectDeclarations (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle}
    (valid : sources.Valid) {exports : ParserState} (known : Specification.Exports exports)
    (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library)
    (accepted : (packageDeclarations other sources exports info).control.position ≠ 0) :
    let file := OriginalFile.packed sources .mainBody
    let header := packageHeader other sources exports info
    let cursor : MainWalk.Cursor := ⟨header, importedFacts header, prior, .empty⟩
    ∃ option final rows checks,
      SelectedDeclarations file info.stateSchema .empty {} info cursor (packageArguments other sources exports info)
        option final rows checks ∧
      (∀ raw, (importedFacts header).Fits (sourceMainInputs info.stateSchema option raw) (freshStores (publicValues exports))) ∧
      PackageNative.PrefixFacts info final.functions library := by
  unfold packageDeclarations at accepted
  let file := OriginalFile.packed sources .mainBody
  let header := packageHeader other sources exports info
  let cursor : MainWalk.Cursor := ⟨header, importedFacts header, prior, .empty⟩
  have bytes : file.prefixBytes = textOf sources := packedText valid
  have positive : header.position ≠ 0 := headerPresent (file := file) (schema := info.stateSchema) (globals := .empty)
    (bits := {}) (library := info) (arguments := packageArguments other sources exports info) (s := Cursor.state cursor) accepted
  have validated := PackageBindings.completeMetadata_valid complete
  have domain := headerDomain other valid known framed typed complete
  have copied := headerCopy (other := other) (sources := sources) (exports := exports) (info := info) positive
  have seed := headerStored (file := file) copied domain known.toTables known.arrays
  have starts := headerStart other sources exports info positive
  have origins := headerOrigins other sources exports info complete
  have full : info.completed = info.routines.length := PackageBindings.completeMetadata_count complete
  obtain ⟨option, final, rows, checks, selected⟩ := selectHeader (file := file) (schema := info.stateSchema) (globals := .empty)
    (bits := {}) (library := info) (s := cursor) valid (bytes ▸ textOf_valid valid) (info.stateSchema_valid typed validated)
    (packageArguments other sources exports info) seed.1 prefixReady.valid ScalarProcedures.LocalTable.empty_valid
    (fun _ => importedFrame domain locals prefixReady.slots prefixReady.length (Nat.le_of_eq full) starts origins)
    (fun _ => importedFits _ _ seed.2) accepted
  have fit (raw) : (importedFacts header).Fits (sourceMainInputs info.stateSchema option raw) (freshStores (publicValues exports)) :=
    importedFits _ _ seed.2
  exact ⟨option, final, rows, checks, selected, fit, (selected.replay [] (fit [])).packagePrefix prefixReady⟩

theorem sourceDeclarations (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle}
    (valid : sources.Valid) {exports : ParserState} (known : Specification.Exports exports)
    (framed : ReaderFrame (textOf sources) exports)
    {info : PackageBindings.Metadata} (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : RoutineLibrary} (locals : prior.locals = [])
    (prefixReady : PackageNative.PrefixFacts info prior library) (raw : Arguments.Runtime.Arguments)
    (accepted : (packageDeclarations other sources exports info).control.position ≠ 0) :
    let file := OriginalFile.packed sources .mainBody
    let header := packageHeader other sources exports info
    ∃ option final rows checks, ChosenArgument file.prefixBytes header (packageArguments other sources exports info) option ∧
      AtBegin (originalMain file info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
        (importedFacts header) (freshStores (publicValues exports)) (packageDeclarations other sources exports info)
        final rows checks prior.routines ∧ PackageNative.PrefixFacts info final.functions library := by
  obtain ⟨option, final, rows, checks, selected, fit, reached⟩ :=
    selectDeclarations other valid known framed typed complete locals prefixReady accepted
  exact ⟨option, final, rows, checks, selected.path.chosen, selected.replay raw (fit raw), reached⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.CurrentMain
