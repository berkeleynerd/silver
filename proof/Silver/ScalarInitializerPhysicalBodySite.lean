module

public import Silver.ScalarInitializerHeaderPhysicalSite
public import Silver.ScalarInitializerMainStatementEntry

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached
open ArrayBindings.InitializerCells

/-- The native body supplies Array_Bindings.Empty_Values to expression
readers. Stored arrays and symbolic array parameters use their body ranges. -/
def bodySite (file : OriginalFile) (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (defs : List Definition) (packages : List Packages.SummaryRoutineEntry)
    (capture : ScalarFunctions.Frame) : ConditionNative.Reached.Site file :=
  ⟨ctx, ofList [], catalog, policy, ctx.model.flow, defs, packages, capture⟩

theorem bodyInvocationFacts {file : OriginalFile} (ctx : Predicate.Native.Context) (catalog : Visibility.Catalog)
    (policy : NativeInput.Policy) (defs : List Definition) (packages : List Packages.SummaryRoutineEntry)
    (capture : ScalarFunctions.Frame) (original : file.Valid) (contextValid : Predicate.Native.ValidContext file.prefixBytes ctx)
    (body : ctx.elaborating = false) (sizes : ∀ name ∈ ctx.names, name.staticLength ≤ maxSourceLength)
    (locals : catalogSignatures catalog.locals ctx.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library) :
    InvocationFacts (bodySite file ctx catalog policy defs packages capture) := by
  let s := bodySite file ctx catalog policy defs packages capture
  have ready : ReachedContext (file := file) ctx.model ctx.model.flow s.bodies s.lengths :=
    ⟨original, contextValid.bounds, contextValid.base, fun a b => ctx.model.flow_join a b,
      modelsRefinement_flow ctx.model [] contextValid.base.size, fun _ => rfl, fun _ _ => rfl, ordinaryLengths sizes⟩
  refine ⟨⟨ready, locals, summaries, contextValid.arrays, ?_, ?_⟩, ?_⟩
  · intro f _
    exact (ctx.model.flow_scalar f (Nat.zero_le _)).trans (ActiveFlow.ranges_zero f.values)
  · intro f _ item member nominal
    exact NamedArrayParameters.componentIntervalsFit_of_full
      (ParseContext.ArraysReady.componentRanges (context := ctx.model) contextValid.arrays body member nominal f)
  · intro f _ _
    exact (flow_singletons ctx.model f []).symm

def BodyReaders (w : PhysicalWorkers) (file : OriginalFile) (ctx : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (f : ActiveFlow) : Prop :=
  ∀ (policy : NativeInput.Policy), (⟨policy.mask.first, policy.mask.after⟩ : Named.NameState).Valid file.prefixBytes →
    ScalarReadEffects.WatchedObject.Typed policy.watch → ∀ p, file.first ≤ p → p ≤ file.prefixBytes.length + 1 →
      ReaderCallsAt w file ⟨file.prefixBytes, ctx, ofList [], catalog, policy⟩ f p
        (NativeInput.callsAt file ctx.model catalog policy f ctx.model.flow
          (CatalogDeclarations.lookup catalog ctx.model.arrayTypes) (initializerLengths file.prefixBytes ctx.model))

def BodyDomain (file : OriginalFile) (c : Predicate.Native.Context) (catalog : Visibility.Catalog) (f : ActiveFlow) : Prop :=
  ∀ (policy : NativeInput.Policy), (⟨policy.mask.first, policy.mask.after⟩ : Named.NameState).Valid file.prefixBytes →
    ScalarReadEffects.WatchedObject.Typed policy.watch → ∀ p, p ≤ file.prefixBytes.length + 1 →
      (⟨file.prefixBytes, c, ArrayBindings.InitializerCells.ofList [], catalog, policy⟩ : Workers.Inputs).outputDomain p f f.count

theorem bodyDomain {file : OriginalFile} {c : Predicate.Native.Context} {catalog : Visibility.Catalog} {f : ActiveFlow}
    (legal : Expressions.ValidText file.prefixBytes) (valid : Predicate.Native.ValidContext file.prefixBytes c)
    (localValid : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (libraryTyped : catalog.library.Typed)
    (formals : Visibility.FormalNamesTyped catalog.formals)
    (flow : Predicate.Native.ValidFlow c f) : BodyDomain file c catalog f := by
  intro policy mask watch p bound
  have cells : ArrayBindings.Native.StorageType (ArrayBindings.InitializerCells.ofList []) := by
    intro slot _ _
    rw [ArrayBindings.InitializerCells.ofList_default [] slot (Nat.zero_le _)]
    decide
  exact ⟨⟨legal, valid, localValid, subtypes, within, mask, cells, libraryTyped, formals, watch⟩, bound, flow, rfl⟩

theorem bodyReaders (physical : PhysicalLibrary) {file : OriginalFile} (c : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (defs : List Definition) (packages : List Packages.SummaryRoutineEntry)
    (capture : ScalarFunctions.Frame) (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (contextValid : Predicate.Native.ValidContext file.prefixBytes c) (body : c.elaborating = false)
    (sizes : ∀ name ∈ c.names, name.staticLength ≤ maxSourceLength)
    (localValid : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (libraryTyped : catalog.library.Typed)
    (formals : Visibility.FormalNamesTyped catalog.formals)
    (locals : catalogSignatures catalog.locals c.arrayTypes = defs.map Definition.signature)
    (summaries : packages.map Packages.SummaryRoutineEntry.summary = ApplicationPackageCalls.completedEnvironment catalog.library)
    (declared : SameDeclarations (CatalogDeclarations.lookup catalog c.arrayTypes) (selectedBodies catalog defs packages capture))
    (f : ActiveFlow) (flowValid : Predicate.Native.ValidFlow c f) :
    BodyReaders physical.toPhysicalWorkers file c catalog f := by
  intro policy mask watch p first bound
  let s := bodySite file c catalog policy defs packages capture
  have allowed := bodyDomain (file := file) (catalog := catalog) legal contextValid localValid subtypes within libraryTyped
    formals flowValid policy mask watch p bound
  have facts := bodyInvocationFacts c catalog policy defs packages capture original contextValid body sizes locals summaries
  exact readerCallsAt_catalogue physical s facts f p first allowed declared

end Silver.ScalarFunctions.Initializers.MainPhysical
