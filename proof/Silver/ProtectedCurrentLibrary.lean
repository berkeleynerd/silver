module

public import Silver.ProtectedOrdinaryInitialLibrary
public import Silver.ProtectedOrdinaryLibraryHistory
public import Silver.ProtectedOrdinaryRoutineMetadata
public import Silver.PackageBindingsCompletionFacts

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages.ProtectedObjects ActionSource OrdinarySource OrdinaryRuntime

attribute [local irreducible] BodyFrame.readBodyWith

/-- The accepted Current package constructs its final callable prefix from
the same specification, protected actions, ordinary declarations and every
ordinary completion. The retained source history includes unused routines. -/
theorem ParsedPackage.ordinary_library {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (physical : ConditionNative.Reached.PhysicalLibrary) (valid : sources.Valid) :
    ∃ specified : Specification.ExportSource reader (sources.prefix .packageSpecification)
        {units := sources.units} parsed.specification,
      ∃ initialP initialLibrary finalP finalLibrary,
        InitialLibrarySource parsed specified initialP initialLibrary ∧
        PrefixFacts parsed.sourceSuffix.routinesStart.info initialP initialLibrary ∧
        initialP.locals = [] ∧
        LibraryHistory physical.toPhysicalWorkers (.packed sources .packageBody)
          (PackageReaders.completionCalls (.packed sources .packageBody) length reader cells base)
          (Mixed.ControlNative.PackageBody.ordinaryCalls (.packed sources .packageBody) length reader cells base)
          (sources.prefix .packageSpecification) parsed.specification specified.seeds
          initialP initialLibrary parsed.sourceSuffix.rows finalP finalLibrary ∧
        PrefixFacts parsed.body.info finalP finalLibrary ∧ finalP.locals = [] := by
  let file : OriginalFile := .packed sources .packageBody
  let suffix := parsed.sourceSuffix
  obtain ⟨specified, initialP, initialLibrary, initialSource, initial, noLocals, scope⟩ :=
    parsed.ordinary_initial_library_source valid
  have source := parsed.suffix_sources valid
  have rowsSource := fun row member => (source.2 row member).1
  have headers := current_routine_headers
    (base := PackageReaders.unitCalls file length reader cells base)
    (expression := MainPhysical.expression file)
    (calls := PackageReaders.completionCalls file length reader cells base)
    suffix.completions rowsSource
  have metadata := current_routine_metadata
    (base := PackageReaders.unitCalls file length reader cells base)
    (expression := MainPhysical.expression file)
    (calls := PackageReaders.completionCalls file length reader cells base)
    suffix.completions scope parsed.complete
  have retained := PackageUnit.routine_prefix
    (base := PackageReaders.unitCalls file length reader cells base)
    (expression := MainPhysical.expression file)
    (calls := PackageReaders.completionCalls file length reader cells base) suffix.completions
  have finalSchema := parsed.body.info.stateSchema_valid (parsed.native_domains valid).2.2
    (completeMetadata_valid parsed.complete)
  have schema : suffix.routinesStart.info.stateSchema.Valid := by
    rw [← state_schema_equal retained.states]
    exact finalSchema
  obtain ⟨finalP, finalLibrary, history, ready, empty⟩ := OrdinaryRuntime.completion_library
    specified parsed.specificationAccepted
    (specification_prefix_valid sources valid .packageSpecification) (specification_seed_typed sources valid.1)
    physical (file := file) valid (specification_prefix_valid sources valid .packageBody)
    (unitCalls := PackageReaders.unitCalls file length reader cells base)
    suffix.completions rowsSource headers metadata.1 metadata.2
    (fun row member => (source.2 row member).2.2) schema initial noLocals
  exact ⟨specified, initialP, initialLibrary, finalP, finalLibrary, initialSource, initial, noLocals, history, ready, empty⟩

/-- Main receives the library constructed from the actual accepted package;
neither a completed prefix nor an ordinary fallback equality is assumed. -/
theorem ParsedPackage.current_library {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (physical : ConditionNative.Reached.PhysicalLibrary) (valid : sources.Valid) :
    ∃ p library, PrefixFacts parsed.body.info p library ∧ p.locals = [] := by
  obtain ⟨_, _, _, p, library, _, _, _, _, ready, empty⟩ := parsed.ordinary_library physical valid
  exact ⟨p, library, ready, empty⟩

end Silver.ApplicationAdmission.Current
