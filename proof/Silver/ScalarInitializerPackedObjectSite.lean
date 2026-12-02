module

public import Silver.ScalarInitializerPackedReaderDeclarations
public import Silver.ScalarInitializerPackedCalleeLocals

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open PackageNative ConditionNative ConditionNative.Reached ApplicationPackageDeclarations
open ArrayBindings.InitializerCells

/-- A package local has no visible array objects. Its initializer reads the
actual typed interval array, including every allowed inactive backing value.
The self-name and the call mask have independent validity conditions. -/
theorem packedObjectReaders (physical : PhysicalLibrary) {file : OriginalFile} (state : ParserState) (cells : Storage)
    (original : file.Valid) (size : ValidText file.prefixBytes) (framed : ReaderFrame file.prefixBytes state)
    (empty : state.arrayNames.names = []) (typedCells : ArrayBindings.Native.StorageType cells) (catalog : Visibility.Catalog)
    (localValid : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (libraryType : catalog.library.Typed)
    (formals : Visibility.FormalNamesTyped catalog.formals)
    (writes : CompletedFunctionWrites catalog.library) : HeaderReaders physical.toPhysicalWorkers file state cells catalog := by
  intro first after c selfMask policy policyValid pos start bounded
  let types := state.arrayNames.types
  let defs := signatureRows catalog types
  let rows := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment catalog.library)
  let s := initializerSite file state cells first after catalog {mask := policy} defs rows emptyFrame
  let f := booleanDeclarationFacts state
  have cv := initializerContext_valid (state := state) (first := first) (after := after)
    ⟨framed.native.base, framed.native.ready, framed.native.bounds⟩ selfMask
  have allowed : s.inputs.valid := ⟨size, cv, localValid, subtypes, within, policyValid, typedCells, libraryType, formals, True.intro⟩
  have flowValid : Predicate.Native.ValidFlow s.context f :=
    ⟨boolean_declaration_facts_bounded state, framed.native.ready.initial framed.native.base.2.2.2.2.2.1 _⟩
  have sizes := fun name member => (framed.typed.names name member).1
  have reached : ReachedContext (file := file) c s.model s.bodies s.lengths :=
    ⟨original, framed.native.bounds, cv.base, fun a b => flow_join c a b cells,
      (fun g i op threshold truth low => flow_refine c g cells i op threshold truth (Nat.le_trans low cv.base.size)),
      fun _ => rfl, fun _ _ => rfl, initializerLengths_valid cells sizes⟩
  have facts : InvocationFacts s := by
    refine ⟨⟨reached, signatureRows_match .., CatalogDeclarations.packageRows_summaries _, cv.arrays, ?_, ?_⟩, fun _ _ _ => rfl⟩
    · intro g _
      exact (projectRanges_scalar _ _ _ _ (Nat.zero_le _)).trans (ActiveFlow.ranges_zero g.values)
    · intro g _ item member
      change item ∈ state.arrayNames.names at member
      rw [empty] at member
      cases member
  exact readerCallsAt_catalogue physical s facts f pos start ⟨allowed, bounded, flowValid, rfl⟩
    (CatalogDeclarations.physicalDeclarations catalog _ within writes)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
