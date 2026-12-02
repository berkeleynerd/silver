module

public import Silver.ScalarWorkerDeclarationEntry
public import Silver.ScalarWorkerDeclarationFunction
public import Silver.ScalarWorkerDeclarationProcedure
public import Silver.ScalarWorkerDeclarationCatalog

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
open Compose Predicate Occurrence Occurrence.Mixed ExpressionFunctions MainWalk ConditionNative.Reached ApplicationPackageDeclarations

/-- Each declaration reads its original physical tables and the callable
prefix at that source position. The completed package catalogue supplies the
summary for each visible function. An ordinary file has the empty catalogue. -/
theorem originalReaders (lib : PhysicalLibrary) {file : OriginalFile} {info : PackageBindings.Metadata}
    (valid : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (within : info.completed ≤ info.routines.length) (typed : info.Typed) (writes : CompletedFunctionWrites info) :
    WorkersAt lib (closedBody lib.toPhysicalWorkers) file info := by
  intro option cursor stores
  dsimp only
  intro frame ready fit cells
  let p := originalMain file info.stateSchema .empty {} option info
  let cat := mainCatalog cursor.parser info
  let rows := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment info)
  have headers := headerReaders lib (file := file) (ctx := p.context) (state := cursor.parser) (before := cursor.facts)
    valid legal frame.valid ready.objects fit cells cat (signatureRows cat cursor.parser.arrayNames.types) rows emptyFrame
    frame.valid.functions ready.objects.subtypes within typed Visibility.FormalNamesTyped.empty (signatureRows_match ..)
    (CatalogDeclarations.packageRows_summaries _) (CatalogDeclarations.physicalDeclarations cat _ within writes)
  exact ⟨operandsOfHeader headers legal frame.valid ready.objects cells frame.valid.functions ready.objects.subtypes
      within typed Visibility.FormalNamesTyped.empty,
    functionAtCursor lib p.arguments valid legal frame.valid frame.first cursor.functions ready.functions frame.functions.locals,
    procedureAtCursor lib p.arguments valid legal frame.valid frame.first cursor.functions ready.functions frame.functions.locals⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.Declaration
