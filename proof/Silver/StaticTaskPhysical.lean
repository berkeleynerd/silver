module

public import Silver.StaticTaskPhysicalCalls
public import Silver.StaticTaskInspectSource
public import Silver.ScalarExpressionCurrentSourceEndpoints

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.StaticTasks.InspectNative.Physical
open Compose ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open ScalarFunctions ScalarFunctions.Occurrence.Mixed ConditionNative ConditionNative.Reached
open ScalarFunctions.Initializers MainPhysical MainPhysical.Application
open WorkerScanner.PackageCompletion (ObjectStorage)

/-- The preceding finite Analyze invocation uses exactly the source library,
bundle, scratch storage and backing supplied to the task inspection. -/
def finite (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) : ApplicationAdmission.AnalysisResult :=
  let actual := WorkerScanner.PackedApplication.callees lib sources represented storage backing
  ApplicationAdmission.Native.analyzeBody.eval actual ((lib.context ambient storage).locals sources)

theorem finite_eq (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) :
    finite lib ambient storage backing sources represented =
      (lib.context ambient storage).answer sources represented :=
  WorkerScanner.PackedApplication.analyze lib ((lib.context ambient storage).locals sources)
    represented storage backing

/-- The direct call equations quantify over every reached frame, even when
no inventory will be returned. Layout is needed only for the unit slices
and declaration entry. The two complete result comparisons are unconditional. -/
structure Comparison (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) : Prop where
  source : ApplicationPackageSourceBridge.Actual.CheckedSource
  workers : CurrentSource.Correspondence lib.readers.physical
  inspector : InspectNative.Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens
  taskSpec : Silver.Source.lex Silver.Source.staticTasksSpec = some (StaticTasks.Native.specification 2)
  taskBody : Silver.Source.lex Silver.Source.staticTasksBody = some (StaticTasks.Native.implementation 2
    StaticTasks.Native.declaration StaticTasks.Native.lookup StaticTasks.Native.loop)
  originals : sources.Valid → ∀ kind,
    (lib.units.unitPrefix sources kind).bytes = sources.prefix kind
  declaration : sources.Valid → ∀ prior first, specificationStart (modelSpecificationCalls lib.readers.static.condition)
    (sources.prefix .packageSpecification) {units := sources.units} = .loop first →
    ∀ wanted, Declaration lib storage backing prior sources first wanted ↔
      wanted = Specification.read lib.readers.static.condition
        (sources.prefix .packageSpecification) first.exports first.info
  body : ∀ (d : Declared (lib.context ambient storage) sources) outer,
    ApplicationPackageFrames.stateValid (sources.prefix .packageBody) d.spec.exports = true →
    startUnit d.calls (sources.prefix .packageBody) d.spec.exports d.spec.info = .continued outer →
    BodyFrame.Native.implementation.eval (physicalStep lib backing sources represented)
      (sources.prefix .packageBody) outer.globals outer.info =
    BodyFrame.readBody d.modelStep (sources.prefix .packageBody) outer.globals outer.info
  analysis : finite lib ambient storage backing sources represented =
    (lib.context ambient storage).answer sources represented
  native : run lib ambient storage backing sources represented =
    InspectNative.run (lib.context ambient storage) sources represented
  inventory : run lib ambient storage backing sources represented =
    inspect (lib.context ambient storage) sources represented

theorem comparison (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle)
    (represented : sources.Representable) :
    Comparison lib ambient storage backing sources represented where
  source := ApplicationPackageSourceBridge.Actual.checked_source
  workers := CurrentSource.actual_correspondence _
  inspector := InspectNative.actual
  taskSpec := StaticTasks.Native.specification_checked
  taskBody := StaticTasks.Native.implementation_checked
  originals valid kind := congrArg ApplicationUnits.Native.SourceValue.bytes
    (ApplicationUnits.interpreted_prefix lib.units lib.unitSource sources valid kind)
  declaration valid prior _ entered := declaration_iff lib storage backing prior valid entered
  body d _ guard started := physical_body lib ambient storage backing d guard started
  analysis := finite_eq ..
  native := run_native ..
  inventory := run_eq ..

variable {lib : SourceLibraries} {ambient : ApplicationNative.Locals} {storage : WrapperStorage}
  {backing : ObjectStorage} {sources : Bundle} {represented : sources.Representable}

/-- This also transports a rejected task inspection. No successful finite
specification or ordinary package execution is an input. -/
theorem selection_iff (answer : Answer (lib.context ambient storage) sources) :
    (finite lib ambient storage backing sources represented).accepted = false ∧
      run lib ambient storage backing sources represented = answer ↔
    ((lib.context ambient storage).answer sources represented).accepted = false ∧
      inspect (lib.context ambient storage) sources represented = answer := by
  rw [finite_eq, run_eq]

theorem selected_reading {a : Inventory (lib.context ambient storage) sources}
    (declined : (finite lib ambient storage backing sources represented).accepted = false)
    (admitted : run lib ambient storage backing sources represented = some a) :
    ((lib.context ambient storage).answer sources represented).accepted = false ∧
      inspect (lib.context ambient storage) sources represented = some a :=
  (selection_iff (backing := backing) (represented := represented) (some a)).mp ⟨declined, admitted⟩

/-- Both physical returns and the subsequent task suffixes belong to this
inventory. The protected readers leave their cursors at the first task. -/
structure Direct (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) {sources : Bundle}
    (a : Inventory (lib.context ambient storage) sources) : Prop where
  declaration : Declaration lib storage backing ambient sources a.original.first a.original.spec
  names : StaticTasks.Native.declaration.eval (lib.units.unitPrefix sources .packageSpecification).bytes
    a.original.spec.exports.position a.original.spec.info = a.original.names
  header :
    let start := (sources.units .packageBody).first
    let text := (lib.units.unitPrefix sources .packageBody).bytes
    let h := Reader.taskContext text start
    BodyContext.context text start = {after := h} ∧ Reader.selected sources = (h != start)
  body : BodyFrame.Native.implementation.eval (physicalStep lib backing sources a.original.valid.1)
    (lib.units.unitPrefix sources .packageBody).bytes a.original.outer.globals a.original.outer.info =
      a.original.completed
  workers :
    let start := (sources.units .packageBody).first
    let text := (lib.units.unitPrefix sources .packageBody).bytes
    readWorkers text a.original.completed.globals.position a.original.completed.info a.original.names
      (Reader.taskContext text start != start) = a.original.workers

theorem direct (a : Inventory (lib.context ambient storage) sources) (backing : ObjectStorage) :
    Direct lib ambient storage backing a := by
  let r := a.original
  let d : Declared (lib.context ambient storage) sources :=
    ⟨r.valid, r.first, r.spec, r.entered, r.declared, r.present, a.declared⟩
  have original (kind : UnitKind) : (lib.units.unitPrefix sources kind).bytes = sources.prefix kind :=
    congrArg ApplicationUnits.Native.SourceValue.bytes
      (ApplicationUnits.interpreted_prefix lib.units lib.unitSource sources r.valid kind)
  refine ⟨(declaration_iff lib storage backing ambient r.valid r.entered r.spec).mpr r.declared.symm,
    ?_, ?_, ?_, ?_⟩
  · rw [original] <;> exact StaticTasks.Native.declared_eq ..
  · rw [original] <;> exact InspectNative.header r.valid
  · rw [original]
    exact (physical_body lib ambient storage backing d r.bodyState r.started).trans r.read
  · rw [original] <;> exact read_workers ..

/-- The instantiated scanner, direct physical results, action table and tool
execution all refer to the same successful fallback. Execution includes the
discharged obligations and the safety and progress of every finite prefix. -/
theorem packed_safety (workers : PhysicalWorkers)
    (execution : PhysicalSource.Execution Silver.Source.outputBodyTokens workers)
    (contracts : PhysicalSource.NativeContracts Silver.Source.outputBodyTokens workers)
    (outer : OuterReaders) (units : ApplicationUnits.Native.Calls)
    (unitSource : ApplicationUnits.InterpretedSource units) (cells : ArrayBindings.InitializerCells.Storage)
    (ambient : ApplicationNative.Locals) (storage : WrapperStorage) (backing : ObjectStorage)
    {sources : Bundle} (represented : sources.Representable) :
    let lib := CurrentSource.libraries workers execution contracts outer units unitSource cells
    let ctx := lib.context ambient storage
    (finite lib ambient storage backing sources represented).accepted = false →
    ∀ a : Inventory ctx sources, run lib ambient storage backing sources represented = some a →
      Comparison lib ambient storage backing sources represented ∧
      (ctx.answer sources represented).accepted = false ∧ inspect ctx sources represented = some a ∧
      Direct lib ambient storage backing a ∧ Exclusion a ∧
      ∀ {host : CurrentTools.Protected.Driver.Host} {Artifact : Type}
        {tools : Tool.Tools a.original.workers.length Artifact},
        Tool.Contract host tools a.reading →
          ∃ artifact steps, Tool.Execution host tools a.reading artifact steps := by
  dsimp only
  intro declined a admitted
  obtain ⟨first, second⟩ := selected_reading declined admitted
  refine ⟨comparison .., first, second, direct a backing, exclusion a, ?_⟩
  intro host Artifact tools contract
  exact a.automatic contract

end Silver.Packages.ProtectedObjects.StaticTasks.InspectNative.Physical
end
