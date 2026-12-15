module

public import Silver.PackageBindingsCompletionFacts
public import Silver.ScalarInitializerPhysicalHeaderWalk
public import Silver.ScalarInitializerPhysicalBodySite
public import Silver.ScalarInitializerPackedReaderDeclarations
public import Silver.ScalarInitializerPackedContext

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ExpressionFunctions.PackageNative ConditionNative ConditionNative.Reached MainWalk

attribute [local irreducible] fromHeader MainPhysical.packageHeader packageArguments mainScan

/-- Every nonterminal header cursor of the selected packed Main reads its own
physical cells and local function declarations together with the completed
package catalogue. Both Main header forms use the actual argument selection. -/
theorem Program.Reading.physicalHeaders {imports reader sources represented ambient answer}
    {p : Program imports reader sources represented ambient answer} (reading : p.Reading) (r : PackedReaders) :
    SelectedHeaderCalls r.physical.toPhysicalWorkers reading.main.declarations.path := by
  let info := p.packageResult.info
  have full : info.completed = info.routines.length := PackageBindings.completeMetadata_count p.complete
  have valid := ApplicationPackageDeclarations.specification_prefix_valid sources p.valid .mainBody
  have libraryTyped := p.packedCataloguesTyped.1
  have writes := (public_function_writes p).1
  apply reading.main.declarations.path.physicalHeaders _ p.valid (fun _ _ _ => (by decide : (Integer.Interval.singleton 0).Bounded))
  intro selection prog cursor args stores frame ready fit typed
  let catalog := mainCatalog cursor.parser info
  let rows := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment info)
  exact headerReaders r.physical (file := .packed sources .mainBody) (ctx := prog.context)
    (state := cursor.parser) (before := cursor.facts) (args := args) (stores := stores)
    p.valid valid frame.valid ready.objects fit typed catalog
    (signatureRows catalog cursor.parser.arrayNames.types) rows emptyFrame frame.valid.functions ready.objects.subtypes
    (Nat.le_of_eq full) libraryTyped Visibility.FormalNamesTyped.empty (signatureRows_match ..) (CatalogDeclarations.packageRows_summaries _)
    (CatalogDeclarations.physicalDeclarations catalog _ (Nat.le_of_eq full) writes)

/-- The same declaration reading supplies the packed Main body entry and its
initial flow. Each physical operand and formal uses the selected catalogue. -/
theorem Program.Reading.bodyEntryReaders {imports reader sources represented ambient answer}
    {p : Program imports reader sources represented ambient answer} (reading : p.Reading) (r : PackedReaders) :
    let file := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers imports.main) sources p.specification.exports p.packageResult.info
    let start := packageBody sources read
    BodyReaders r.physical.toPhysicalWorkers file (Adapter.contextOf start)
      (mainCatalog start.state p.packageResult.info) (bodyOf start).facts := by
  let info := p.packageResult.info
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers imports.main) sources p.specification.exports info
  let start := packageBody sources read
  let ctx := Adapter.contextOf start
  let catalog := mainCatalog start.state info
  let entries := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment info)
  have full : info.completed = info.routines.length := PackageBindings.completeMetadata_count p.complete
  have libraryTyped := p.packedCataloguesTyped.1
  have earlier := ApplicationPackageMain.metadata_states_before_main (PackageBindings.completeMetadata_valid p.complete)
  rw [p.history.final_units] at earlier
  have began := reading.main.declarations.replay [] (reading.main.initialFit [])
  have framed : StatementFrame file start info := began.statementFrame libraryTyped earlier read.control.assignedInFunctions false
  exact bodyReaders r.physical (file := file) ctx catalog (signatureRows catalog ctx.arrayTypes) entries emptyFrame
    p.valid (ApplicationPackageDeclarations.specification_prefix_valid sources p.valid .mainBody) (Adapter.context_valid _ start framed.valid) rfl framed.sizes
    framed.valid.base.functions framed.valid.base.2.2.2.2.2.2.2.1 (Nat.le_of_eq full) libraryTyped
    Visibility.FormalNamesTyped.empty (signatureRows_match ..) (CatalogDeclarations.packageRows_summaries _)
    (CatalogDeclarations.physicalDeclarations catalog _ (Nat.le_of_eq full) (public_function_writes p).1) _ (Adapter.initial_flow_valid _ start framed.valid)

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
