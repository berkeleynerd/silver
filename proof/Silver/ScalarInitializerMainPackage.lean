module

public import Silver.PackageBindingsCompletionFacts
public import Silver.ScalarInitializerMainDeclarationPath
public import Silver.ScalarInitializerMainImported
public import Silver.ScalarExpressionFunctionPackageNativeSuccessor
public import Silver.ApplicationPackageMainRuntimeInitialization

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed MainWalk ExpressionFunctions
open ApplicationPackageMain ApplicationPackageFrames ApplicationPackageDeclarations ApplicationPackageRoutineClosedFrames

/-- Imported public constants occupy Main's local slots. Their values come
from the completed call-free specification declaration table. -/
def publicValues (exports : ParserState) : Frame :=
  ⟨Integer.Constants.store (ScalarExpression.constants exports.scalarNames), BooleanBindings.initialValues exports.booleanNames⟩

def packageHeader (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle) (exports : ParserState)
    (info : PackageBindings.Metadata) : ParserState :=
  ApplicationPackageFrames.importedFrame (textOf sources) exports info (mainStart (DeclarationLibraries.model other) sources info)

def packageArguments (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) : Bool :=
  (contextClauses (DeclarationLibraries.model other) sources info).argumentsWith &&
    decide ((argumentAt (textOf sources) (packageHeader other sources exports info)).position ≠ 0)

def packageIOLoaded (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (info : PackageBindings.Metadata) : Bool :=
  let clauses := contextClauses (DeclarationLibraries.model other) sources info
  clauses.ioWith || clauses.argumentsWith

noncomputable def packageDeclarations (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata) : State :=
  let s := packageHeader other sources exports info
  fromHeader (.packed sources .mainBody) info.stateSchema .empty {} info (packageArguments other sources exports info) ⟨s, (importedFacts s).cells⟩

theorem packedText {sources : ApplicationUnits.Bundle} (valid : sources.Valid) :
    (OriginalFile.packed sources .mainBody).prefixBytes = textOf sources := by
  change sources.pool.take ((sources.units .mainBody).after - 1) = sources.pool.take sources.used
  rw [valid.2.2.2.2.2.2.2]
  rfl

theorem headerCopy {other sources exports info}
    (present : (packageHeader other sources exports info).position ≠ 0) :
    packageHeader other sources exports info = importedFrameRaw exports info (mainStart (DeclarationLibraries.model other) sources info) := by
  unfold packageHeader ApplicationPackageFrames.importedFrame at present ⊢
  dsimp only at present ⊢
  split at present
  · exact ite_eq_left (by assumption)
  · exact False.elim (present rfl)

theorem AtBegin.packagePrefix {sources info option raw initial stores result final rows checks} {prior : Prefix}
    {library : Packages.RoutineLibrary}
    (atBegin : AtBegin (originalMain (.packed sources .mainBody) info.stateSchema .empty {} option info)
      (sourceMainInputs info.stateSchema option raw) initial stores result final rows checks prior.routines)
    (before : PackageNative.PrefixFacts info prior library) : PackageNative.PrefixFacts info final.functions library := by
  refine ⟨atBegin.ready.functions, ?_, ?_, atBegin.frame.functions.slots, before.members, before.typed, before.localOn,
    ?_, before.validProcedures, before.procedureSlots⟩
  · rw [atBegin.routines, before.length]
  · unfold Prefix.StoredReads
    rw [atBegin.routines]
    exact before.reads
  · unfold Prefix.RunsIn
    rw [atBegin.routines]
    exact before.agrees

private theorem copiedPosition {h exports info position} (copied : h = importedFrameRaw exports info position) :
    h.position = position := congrArg ParserState.position copied

theorem headerStart (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata)
    (present : (packageHeader other sources exports info).position ≠ 0) :
    (sources.units .mainBody).first ≤ (packageHeader other sources exports info).position := by
  have copy := headerCopy (other := other) (sources := sources) (exports := exports) (info := info) present
  have pos := copiedPosition copy
  rw [pos] at present ⊢
  exact Nat.le_of_lt (main_start_after other sources info present)

theorem headerOrigins (other : ApplicationPackageMain.Calls) (sources : ApplicationUnits.Bundle)
    (exports : ParserState) (info : PackageBindings.Metadata)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true) :
    ScalarsFrom (sources.units .mainBody).first (packageHeader other sources exports info).scalarNames := by
  have name := PackageBindings.SourceBridge.validMetadata_name_and_main PackageBindings.Native.modelCalls
    PackageBindings.Native.model_primitives PackageBindings.Native.model_equations _ _ (PackageBindings.completeMetadata_valid complete)
  exact imported_scalars_checked (Nat.ne_of_gt (ApplicationPackageNames.Native.validName_domain name.1).2.1)

theorem specificationArgumentAbsent {sources : ApplicationUnits.Bundle} {reader : BooleanElaboration.Native.Reader}
    {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification) :
    specification.exports.dynamicFirst = 0 := by
  have spec := readSpecification_exec reader (sources.prefix .packageSpecification) {units := sources.units}
  rw [specified] at spec
  exact (specification_tables (reader := reader) rfl rfl spec).dynamicFirst

theorem headerDomain (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (spec : SpecificationExec (modelSpecificationCalls reader) (sources.prefix .packageSpecification) {units := sources.units} specification)
    (framed : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true) :
    DeclarationEntry (OriginalFile.packed sources .mainBody).prefixBytes (packageHeader other sources specification.exports info) := by
  rw [packedText valid]
  exact imported_entry framed (imported_header_domain typed complete).2.1 (ExportFacts.specification_values spec)
    (specification_tables rfl rfl spec) _

theorem headerStored {file : OriginalFile} {info : PackageBindings.Metadata} {exports h : ParserState} {position : Nat}
    (copied : h = importedFrameRaw exports info position)
    (domain : DeclarationEntry file.prefixBytes h) (tables : Tables exports) (noArrays : exports.arrayNames = {}) :
    StoredPrefix file (mainContext info.stateSchema .empty {} false) h (importedFacts h) ∧
      Integer.Fits (ScalarExpression.ranges h.scalarNames) (publicValues exports).integers := by
  subst h
  have equal : ScalarExpression.constants (importedFrameRaw exports info position).scalarNames = ScalarExpression.constants exports.scalarNames := by
    simp only [importedFrameRaw, ScalarExpression.constants, List.map_map, Function.comp_def]
  refine ⟨importedStored domain noArrays tables.dynamicFirst tables.names, ?_⟩
  rw [ScalarExpression.static_ranges domain.static, equal]
  exact Integer.Constants.fits _

attribute [local irreducible] fromHeader packageHeader packageArguments DeclarationLibraries.model

/-- Start at the actual packed-unit context and imported specification frame.
Every Main-local declaration retains the completed package library at its
original ordinals. Both process-argument branches return the same native
parser and initializer-cell state that the executable section receives. -/
theorem selectPackageDeclarations (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (framed : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : Packages.RoutineLibrary} (locals : prior.locals = []) (prefixReady : PackageNative.PrefixFacts info prior library)
    (accepted : (packageDeclarations other sources specification.exports info).control.position ≠ 0) :
    let f := OriginalFile.packed sources .mainBody
    let h := packageHeader other sources specification.exports info
    let header : MainWalk.Cursor := ⟨h, importedFacts h, prior, .empty⟩
    ∃ option final rows checks,
      SelectedDeclarations f info.stateSchema .empty {} info header (packageArguments other sources specification.exports info) option final rows checks ∧
      (∀ raw, (importedFacts h).Fits (sourceMainInputs info.stateSchema option raw) (freshStores (publicValues specification.exports))) ∧
      PackageNative.PrefixFacts info final.functions library := by
  unfold packageDeclarations at accepted
  let file := OriginalFile.packed sources .mainBody
  let h := packageHeader other sources specification.exports info
  let s : MainWalk.Cursor := ⟨h, importedFacts h, prior, .empty⟩
  have textEq : file.prefixBytes = textOf sources := packedText valid
  have positive : h.position ≠ 0 := headerPresent (file := file) (schema := info.stateSchema) (globals := .empty) (bits := {})
    (library := info) (arguments := packageArguments other sources specification.exports info) (s := Cursor.state s) accepted
  have validated := (PackageBindings.completeMetadata_valid complete)
  have spec := readSpecification_exec reader (sources.prefix .packageSpecification) {units := sources.units}
  rw [specified] at spec
  have domain := headerDomain other valid spec framed typed complete
  have copied := headerCopy (other := other) (sources := sources) (exports := specification.exports) (info := info) positive
  have seed := headerStored (file := file) copied domain (specification_tables (reader := reader) rfl rfl spec)
    (RuntimeArraySeed.specification_seed spec).arrays
  have starts := headerStart other sources specification.exports info positive
  have origins := headerOrigins other sources specification.exports info complete
  have full : info.completed = info.routines.length := PackageBindings.completeMetadata_count complete
  obtain ⟨option, final, rows, checks, selected⟩ := selectHeader (file := file) (schema := info.stateSchema) (globals := .empty)
    (bits := {}) (library := info) (s := s) valid (textEq ▸ textOf_valid valid) (info.stateSchema_valid typed validated)
    (packageArguments other sources specification.exports info) seed.1 prefixReady.valid
    ScalarProcedures.LocalTable.empty_valid (fun _ => importedFrame domain locals prefixReady.slots prefixReady.length (Nat.le_of_eq full) starts origins)
    (fun _ => importedFits _ _ seed.2) accepted
  have fit (raw) : (importedFacts h).Fits (sourceMainInputs info.stateSchema option raw) (freshStores (publicValues specification.exports)) :=
    importedFits _ _ seed.2
  exact ⟨option, final, rows, checks, selected, fit, (selected.replay [] (fit [])).packagePrefix prefixReady⟩

theorem sourcePackage (other : ApplicationPackageMain.Calls) {sources : ApplicationUnits.Bundle} (valid : sources.Valid)
    {reader : BooleanElaboration.Native.Reader} {specification : SpecificationResult}
    (specified : readSpecification reader (sources.prefix .packageSpecification) {units := sources.units} = specification)
    (framed : ReaderFrame (textOf sources) specification.exports)
    {info : PackageBindings.Metadata} (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (textOf sources)) info = true)
    {prior : Prefix} {library : Packages.RoutineLibrary} (locals : prior.locals = []) (prefixReady : PackageNative.PrefixFacts info prior library)
    (raw : Arguments.Runtime.Arguments) (accepted : (packageDeclarations other sources specification.exports info).control.position ≠ 0) :
    let f := OriginalFile.packed sources .mainBody
    let h := packageHeader other sources specification.exports info
    ∃ option final rows checks, ChosenArgument f.prefixBytes h (packageArguments other sources specification.exports info) option ∧
      AtBegin (originalMain f info.stateSchema .empty {} option info) (sourceMainInputs info.stateSchema option raw)
        (importedFacts h) (freshStores (publicValues specification.exports)) (packageDeclarations other sources specification.exports info)
        final rows checks prior.routines ∧ PackageNative.PrefixFacts info final.functions library := by
  obtain ⟨option, final, rows, checks, selected, fit, reached⟩ :=
    selectPackageDeclarations other valid specified framed typed complete locals prefixReady accepted
  exact ⟨option, final, rows, checks, selected.path.chosen, selected.replay raw (fit raw), reached⟩

end Silver.ScalarFunctions.Initializers.MainPhysical
