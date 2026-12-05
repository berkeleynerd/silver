module

public import Silver.ScalarWorkerMainCalls
public import Silver.ScalarWorkerClosedScanner
public import Silver.ScalarInitializerSingleWorkerBody

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
open Compose Predicate Occurrence Occurrence.Mixed ConditionNative.Reached ApplicationPackages

attribute [local irreducible] fromHeader singleDeclarations Single.chosenScan

private theorem frame_scan (lib : PhysicalLibrary) (text : Source) (legal : Expressions.ValidText text)
    (start : ScanResult) (framed : StatementFrame (.single text) start {}) :
    mainScan lib.toPhysicalWorkers (.single text) .ordinary start {} =
      MainPhysical.mainScan (.single text) .ordinary start {} := by
  let file : OriginalFile := .single text
  let scope := statementScope file start {}
  let first := applicationOf (bodyOf start)
  let tables := fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes
  let p := statementMachine file (Adapter.contextOf start) tables
  let site : ControlNative.Ordinary.Invocation := ⟨.bodyCall .endOnly true, scope, first⟩
  have family := Single.emptyBodyWorkerFamily lib (file := file) (Adapter.contextOf start) scope.catalog rfl True.intro legal
    rfl framed.sizes framed.valid.base.functions framed.valid.base.2.2.2.2.2.2.2.1 Visibility.FormalNamesTyped.empty
    (bodies := tables scope.catalog) (fun _ => rfl)
  have entry : ControlNative.Ordinary.PhysicalEntry lib.toPhysicalWorkers p scope first :=
    ⟨framed.local tables, framed.entry True.intro tables, family, Adapter.context_valid _ start framed.valid,
     Adapter.initial_flow_valid _ start framed.valid⟩
  have returned := OrdinaryScan.read_equal lib p (fun _ => rfl) site entry trivial
  unfold mainScan statementTail MainPhysical.mainScan MainPhysical.statementTail
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  exact returned

/-- The first positive declaration result establishes the frame before Read_Body
starts. This equality covers every subsequent body and footer outcome. -/
theorem single_main (lib : PhysicalLibrary) {text : Source} (legal : Expressions.ValidText text) (form : Predicate.Form)
    (declared : (singleDeclarations text form).control.position ≠ 0) :
    mainScan lib.toPhysicalWorkers (.single text) .ordinary (Single.start text form) {} =
      MainPhysical.mainScan (.single text) .ordinary (Single.start text form) {} := by
  obtain ⟨_, _, _, _, _, beginning⟩ := sourceSingle legal form [] declared
  have typed : ({} : PackageBindings.Metadata).Typed := by simp [PackageBindings.Metadata.Typed, PackageBindings.NameSpan.Typed]
  let assigned := (Single.chosenScan text form).assigned || (singleDeclarations text form).control.assignedInFunctions
  have framed : StatementFrame (.single text) (Single.start text form) {} :=
    beginning.statementFrame typed (fun _ absent => by cases absent) assigned false
  exact frame_scan lib text legal (Single.start text form) framed

/-- Evaluate the original adapter's context, body call operands and returned
scan with the worker-backed Read_Body at the actual source token. -/
noncomputable def readStatements (w : PhysicalWorkers) (text : Source) (scan : ScanResult) (token : ShellToken) : ScanResult :=
  let frame : Adapter.Frame := {text, scan, token}
  let entered := {frame with context := Adapter.adapterFunction.context.eval BodyNative.modelCalls frame}
  let call := Single.bodyCall
  let root := call.context.eval BodyNative.modelCalls entered
  let before := call.before.eval BodyNative.modelCalls entered
  let stop := call.stop.eval BodyNative.modelCalls entered
  let catalog := mainCatalog (call.catalogState.eval BodyNative.modelCalls entered) {}
  let procedures := call.procedures.eval BodyNative.modelCalls entered
  let result := statementTail w .ordinary (.single text) root text root.model (applicationOf before) stop true catalog procedures
  Adapter.adapterFunction.returned.eval BodyNative.modelCalls {entered with result}

attribute [local irreducible] statementTail MainPhysical.statementTail

private theorem read_end (w : PhysicalWorkers) (text : Source) (start : ScanResult) :
    let out := mainScan w (.single text) .ordinary start {}
    readStatements w text start (.word "end") =
      (if out.scan.position = 0 ∨ out.scan.outputOnInvalid ∨ !completed out.scan.facts.path ∨
        (start.state.dynamicFirst = 0 ∧ out.scan.calledUses.requiresArguments) then invalidScan
       else expandBody start.state out.scan out.queriesValidity) := by
  let out := mainScan w (.single text) .ordinary start {}
  change (if decide (out.scan.position = 0) || out.scan.outputOnInvalid || !completed out.scan.facts.path ||
      (decide (start.state.dynamicFirst = 0) && out.scan.calledUses.requiresArguments) then invalidScan else
    Adapter.expand (Adapter.contextOf start) out.scan start.state out.queriesValidity) = _
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Adapter.expand_model, or_assoc]
  rfl

theorem read_statements (lib : PhysicalLibrary) {text : Source} (legal : Expressions.ValidText text) (form : Predicate.Form)
    (declared : (singleDeclarations text form).control.position ≠ 0) :
    readStatements lib.toPhysicalWorkers text (Single.start text form) (.word "end") =
      Single.readStatements text (Single.start text form) (.word "end") := by
  rw [read_end, Single.readEnd, single_main lib legal form declared]

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner
