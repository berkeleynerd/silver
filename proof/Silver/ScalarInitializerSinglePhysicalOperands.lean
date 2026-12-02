module

public import Silver.ScalarInitializerHeaderPhysicalSite

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

theorem singleDeclarations_match (catalog : Visibility.Catalog) (types : ArrayBindings.TypeEnvironment)
    (library : catalog.library = {}) : SameDeclarations (CatalogDeclarations.lookup catalog types)
      (selectedBodies catalog (signatureRows catalog types) [] emptyFrame) := by
  intro id
  cases id with
  | localFunction i => exact localDeclaration _ _ _ _ _ (signatureRows_match ..) i
  | packageFunction i =>
    cases i with
    | zero => rfl
    | succ i => simp [CatalogDeclarations.lookup, selectedBodies, summaryBody, Packages.lookupRoutine, library]

theorem singleHeaderReaders (physical : PhysicalLibrary) {text : Source} {ctx state before args stores}
    (legal : Expressions.ValidText text) (parser : Expressions.ValidState text state)
    (stored : StoredPrefix (.single text) ctx state before) (fit : before.Fits args stores)
    (typed : ArrayBindings.Native.StorageType before.cells) :
    HeaderReaders physical.toPhysicalWorkers (.single text) state before.cells (mainCatalog state {}) := by
  let catalog := mainCatalog state {}
  have libraryTyped : ({} : PackageBindings.Metadata).Typed := by
    simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  exact headerReaders physical (file := .single text) True.intro legal parser stored fit typed catalog (signatureRows catalog state.arrayNames.types)
    [] emptyFrame parser.functions stored.subtypes (Nat.zero_le _) libraryTyped Visibility.FormalNamesTyped.empty (signatureRows_match ..)
    rfl (singleDeclarations_match _ _ rfl)

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
