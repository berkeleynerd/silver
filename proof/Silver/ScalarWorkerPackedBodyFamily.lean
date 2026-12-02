module

public import Silver.ScalarInitializerBodyPhysicalFrame
public import Silver.ScalarWorkerDeclarationCatalog

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

/-- Every scope of a packed body shares its physically selected callable
catalogue. Loop-local scalar names may differ from the outer names. -/
theorem packedBodyWorkerFamily (physical : PhysicalLibrary) {file : OriginalFile} (root : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (body : root.elaborating = false) (sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength)
    (locals : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (within : catalog.library.completed ≤ catalog.library.routines.length) (typed : catalog.library.Typed)
    (formals : Visibility.FormalNamesTyped catalog.formals)
    (writes : ApplicationPackageDeclarations.CompletedFunctionWrites catalog.library) {bodies}
    (same : SameDeclarations (CatalogDeclarations.lookup catalog root.arrayTypes) bodies) :
    BodyWorkerFamily physical.toPhysicalWorkers file root catalog bodies := by
  intro names f
  dsimp only
  intro valid flow
  let c := {root with scalarNames := names}
  let entries := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment catalog.library)
  have reads := bodyReaders physical (file := file) c catalog (signatureRows catalog c.arrayTypes) entries emptyFrame
    original legal valid body sizes locals subtypes within typed formals (signatureRows_match ..)
    (CatalogDeclarations.packageRows_summaries _) (CatalogDeclarations.physicalDeclarations catalog _ within writes) f flow
  exact bodyWorkerFrame reads (bodyDomain (file := file) (catalog := catalog) legal valid locals subtypes within typed formals flow) same

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
