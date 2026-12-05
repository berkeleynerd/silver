module

public import Silver.ScalarControlOrdinaryWorkerBody
public import Silver.ScalarInitializerSingleBodyReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Single
open Compose Predicate Occurrence Occurrence.Mixed ApplicationPackages Packages ConditionNative.Reached
open ControlNative.Ordinary (OriginalBody)

noncomputable def bodyMachine (file : OriginalFile) (start : ScanResult) (functions : ExpressionFunctions.Prefix) :
    OriginalBody file :=
  let scope := statementScope file start {}
  statementMachine file (Adapter.contextOf start)
    (ControlNative.Ordinary.atCatalog (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
      scope.catalog (functions.bodies (initialState [])))

def SelectedCompilation.StatementWorkers {budget text result} (selected : SelectedCompilation budget text result)
    (w : PhysicalWorkers) : Prop :=
  let entry := start text selected.form
  let scope := statementScope (.single text) entry {}
  let p := bodyMachine (.single text) entry selected.main.final.functions
  Predicate.Native.ValidFlow (Adapter.contextOf entry) (mainScan (.single text) .ordinary entry {}).scan.facts ∧
    ControlNative.Ordinary.WorkerTrace w p ⟨.bodyCall .endOnly true, scope, applicationOf (bodyOf entry)⟩ selected.main.code

attribute [local irreducible] fromHeader mainScan formResult singleHeader chosenScan

theorem SelectedCompilation.statementWorkers {budget text result} (selected : SelectedCompilation budget text result)
    (physical : PhysicalLibrary) : selected.StatementWorkers physical.toPhysicalWorkers := by
  let file : OriginalFile := .single text
  let entry := start text selected.form
  let scope := statementScope file entry {}
  let first := applicationOf (bodyOf entry)
  let raw := statementMachine file (Adapter.contextOf entry) (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
  let static := selected.main.final.functions.bodies (initialState [])
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies scope.catalog static
  let machine := statementMachine file (Adapter.contextOf entry) tables
  let assigned := (chosenScan text selected.form).assigned || (singleDeclarations text selected.form).control.assignedInFunctions
  have beginning := selected.main.declarations.replay [] (selected.main.initialFit [])
  have typed : ({} : PackageBindings.Metadata).Typed := by simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  have fr : StatementFrame file entry {} := beginning.statementFrame typed (fun _ absent => by cases absent) assigned false
  obtain ⟨same, _⟩ := beginning.statementTables .empty rfl SharedEnvironment.empty_localOn
    (ExpressionFunctions.PackageNative.PrefixFacts.initial {} rfl).procedureSlots (initialState []) assigned false
  have matched : SameDeclarations (CatalogDeclarations.lookup scope.catalog scope.ctx.arrayTypes) (tables scope.catalog) := by
    rw [show tables scope.catalog = static from ControlNative.Ordinary.atCatalog_selected ..]; exact same
  have equality : mainScan file .ordinary entry {} = machine.ordinary_scan scope first .endOnly true := by
    unfold mainScan statementTail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact raw.scan_at_catalog scope same first .endOnly true
  have family := emptyBodyWorkerFamily physical (file := file) (Adapter.contextOf entry) scope.catalog rfl True.intro
    (acceptedForm selected.selection.accepted).1 rfl fr.sizes fr.valid.base.functions fr.valid.base.2.2.2.2.2.2.2.1
    Visibility.FormalNamesTyped.empty matched
  have legal : ControlNative.Ordinary.PhysicalEntry physical.toPhysicalWorkers machine scope first :=
    ⟨fr.local tables, fr.entry True.intro tables, family,
      Adapter.context_valid _ entry fr.valid, Adapter.initial_flow_valid _ entry fr.valid⟩
  have live : (machine.ordinary_scan scope first .endOnly true).scan.position ≠ 0 := equality ▸ selected.footer.body
  obtain ⟨flow, trace⟩ := ControlNative.Ordinary.body_workers machine (scope := scope) (before := first)
    (stop := .endOnly) (required := true) physical (fun _ => rfl) legal live selected.main.original.anchored
  exact ⟨equality ▸ flow, trace⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Single
