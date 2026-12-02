module

public import Silver.ScalarInitializerPhysicalBodySite
public import Silver.ScalarInitializerSinglePhysicalOperands
public import Silver.ScalarInitializerSingleSelectedExecution
public import Silver.FunctionDeclarationBodyDomains

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative ConditionNative.Reached

theorem emptyLibraryBody (physical : PhysicalLibrary) {file : OriginalFile} (c : Predicate.Native.Context)
    (catalog : Visibility.Catalog) (empty : catalog.library = {}) (original : file.Valid) (legal : Expressions.ValidText file.prefixBytes)
    (contextValid : Predicate.Native.ValidContext file.prefixBytes c) (body : c.elaborating = false)
    (sizes : ∀ name ∈ c.names, name.staticLength ≤ maxSourceLength)
    (valid : FunctionBindings.ValidMetadata file.prefixBytes catalog.locals)
    (subtypes : IntegerSubtypes.ValidEnvironment file.prefixBytes catalog.subtypes)
    (formals : Visibility.FormalNamesTyped catalog.formals) (f : ActiveFlow) (flowValid : Predicate.Native.ValidFlow c f) :
    BodyReaders physical.toPhysicalWorkers file c catalog f := by
  have typed : catalog.library.Typed := by rw [empty]; simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  exact bodyReaders physical c catalog (signatureRows catalog c.arrayTypes) [] emptyFrame original legal contextValid body sizes
    valid subtypes (empty ▸ Nat.zero_le _) typed formals (signatureRows_match ..) (by rw [empty]; rfl)
    (singleDeclarations_match _ _ empty) f flowValid

attribute [local irreducible] fromHeader mainScan formResult singleHeader chosenScan

theorem SelectedCompilation.bodyEntryReaders {budget text result} (selected : SelectedCompilation budget text result)
    (physical : PhysicalLibrary) : let entry := start text selected.form
    BodyReaders physical.toPhysicalWorkers (.single text) (Adapter.contextOf entry)
      (mainCatalog entry.state {}) (bodyOf entry).facts := by
  let entry := start text selected.form
  let read := singleDeclarations text selected.form
  let assigned := (chosenScan text selected.form).assigned || read.control.assignedInFunctions
  have beginning := selected.main.declarations.replay [] (selected.main.initialFit [])
  have typed : ({} : PackageBindings.Metadata).Typed := by simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  have fr : StatementFrame (.single text) entry {} := beginning.statementFrame typed (fun _ h => by cases h) assigned false
  exact emptyLibraryBody physical (file := .single text) (Adapter.contextOf entry) (mainCatalog entry.state {}) rfl True.intro (acceptedForm selected.selection.accepted).1
    (Adapter.context_valid _ entry fr.valid) rfl fr.sizes fr.valid.base.functions fr.valid.base.2.2.2.2.2.2.2.1
    Visibility.FormalNamesTyped.empty _ (Adapter.initial_flow_valid _ entry fr.valid)

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
