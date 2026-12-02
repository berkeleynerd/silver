module

public import Silver.ScalarInitializerBodyWorkerReturns
public import Silver.ScalarInitializerSingleBodyReaders
public import Silver.ScalarProcedureCallWatchRepresentation

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

/-- The actual source table and flow seen by a body worker. Integer,
condition and formal-input results are those returned by the physical calls.
A present watch supplies the component bounds of its defining name. -/
def BodyWorkerFrame (w : PhysicalWorkers) (file : OriginalFile) (c : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (bodies : Bodies) (f : ActiveFlow) : Prop :=
  ∀ (policy : NativeInput.Policy), (⟨policy.mask.first, policy.mask.after⟩ : Named.NameState).Valid file.prefixBytes →
    ScalarReadEffects.WatchedObject.Typed policy.watch → ∀ q, file.first ≤ q → q ≤ file.prefixBytes.length + 1 →
    let inputs : Workers.Inputs := ⟨file.prefixBytes, c, ArrayBindings.InitializerCells.ofList [], catalog, policy⟩
    inputs.outputDomain q f f.count ∧ ReaderCallsAt w file inputs f q
      (NativeInput.callsAt file c.model catalog policy f c.model.flow bodies (initializerLengths file.prefixBytes c.model))

theorem bodyWorkerFrame {file : OriginalFile} {c catalog bodies f} {w : PhysicalWorkers}
    (reads : BodyReaders w file c catalog f) (domain : BodyDomain file c catalog f)
    (same : SameDeclarations (CatalogDeclarations.lookup catalog c.model.arrayTypes) bodies) :
    BodyWorkerFrame w file c catalog bodies f := by
  intro policy mask watch q first bound
  refine ⟨domain policy mask watch q bound, ?_⟩
  rw [← NativeInput.callsAt_declarations file c.model catalog policy f c.model.flow
    (initializerLengths file.prefixBytes c.model) same]
  exact reads policy mask watch q first bound

theorem BodyWorkerFrame.returns {file : OriginalFile} {c catalog bodies f} {lib : PhysicalLibrary}
    (frame : BodyWorkerFrame lib.toPhysicalWorkers file c catalog bodies f)
    (policy : NativeInput.Policy) (mask : (⟨policy.mask.first, policy.mask.after⟩ : Named.NameState).Valid file.prefixBytes)
    (watch : ScalarReadEffects.WatchedObject.Typed policy.watch) (q : Nat) (first : file.first ≤ q) (bound : q ≤ file.prefixBytes.length + 1) :
    let source := NativeInput.callsAt file c.model catalog policy f c.model.flow bodies (initializerLengths file.prefixBytes c.model)
    (source.integer q).bounds.Bounded ∧ Predicate.Native.ValidFlow c (source.boolean q).1.whenTrue ∧
      Predicate.Native.ValidFlow c (source.boolean q).1.whenFalse := by
  obtain ⟨allowed, same⟩ := frame policy mask watch q first bound
  exact ReaderCallsAt.validReturns lib same allowed

/-- A loop copies all native context fields except the integer-name table.
The enclosing statement or declaration supplies the same callable catalogue. -/
def BodyWorkerFamily (w : PhysicalWorkers) (file : OriginalFile) (root : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (bodies : Bodies) : Prop :=
  ∀ names f, let c := {root with scalarNames := names}
    Predicate.Native.ValidContext file.prefixBytes c → Predicate.Native.ValidFlow c f → BodyWorkerFrame w file c catalog bodies f

theorem Single.emptyBodyWorkerFamily (physical : PhysicalLibrary) {file : OriginalFile} (root : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (empty : catalog.library = {}) (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (body : root.elaborating = false) (sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength)
    (valid : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (formals : Visibility.FormalNamesTyped catalog.formals) {bodies}
    (declared : SameDeclarations (CatalogDeclarations.lookup catalog root.arrayTypes) bodies) :
    BodyWorkerFamily physical.toPhysicalWorkers file root catalog bodies := by
  intro names f
  dsimp only
  intro cv fv
  let c := {root with scalarNames := names}
  have reads := emptyLibraryBody physical (file := file) c catalog empty original legal cv body sizes valid subtypes formals f fv
  have typed : catalog.library.Typed := by rw [empty]; simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  exact bodyWorkerFrame reads (bodyDomain (catalog := catalog) legal cv valid subtypes (empty ▸ Nat.zero_le _) typed formals fv) declared

end Silver.ScalarFunctions.Initializers.MainPhysical
