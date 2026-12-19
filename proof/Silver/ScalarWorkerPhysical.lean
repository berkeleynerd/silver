module

public import Silver.ScalarWorkerPhysicalCalls

@[expose] public section
noncomputable section

namespace Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
open Compose ApplicationUnits ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open ScalarFunctions.Initializers MainPhysical.Application
open MainPhysical.WorkerScanner.PackageCompletion (ObjectStorage)
open StaticTasks
open StaticTasks.InspectNative (physicalStep)
open StaticTasks.InspectNative.Physical (Declaration declaration_iff)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

/-- Quantify over reached calls before inspecting their results. A rejected
protected declaration, malformed task declaration, rejected operation,
failing helper or incomplete task suffix returns the same value, including
partially written metadata, as the reader used by admission. -/
structure Comparison (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle) : Prop where
  lexical : StaticTasks.Native.Lexical.Checked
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
  signature : ∀ (s : Admission.Start (lib.context ambient storage) sources) wanted,
    Signature lib.units storage s wanted ↔ wanted = s.signature
  imported : ∀ (s : Admission.Start (lib.context ambient storage) sources) calls wanted,
    ImportedSignature lib.units storage s calls wanted ↔ wanted = s.signature
  names : ∀ (s : Admission.Start (lib.context ambient storage) sources) c,
    ScalarReader.Bridge.readDeclarations c (lib.units.unitPrefix sources .packageSpecification).bytes
      s.frame.position s.signature.info = s.names
  body : ∀ (s : Admission.Start (lib.context ambient storage) sources) outer,
    ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true →
    startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info = .continued outer →
    BodyFrame.Native.implementation.eval (physicalStep lib backing sources s.valid.1)
      (lib.units.unitPrefix sources .packageBody).bytes outer.globals outer.info =
    BodyFrame.readBody s.step (sources.prefix .packageBody) outer.globals outer.info
  ordinary : ∀ (s : Admission.Start (lib.context ambient storage) sources) outer result,
    ApplicationPackageFrames.stateValid (sources.prefix .packageBody) s.frame = true →
    startUnit s.unitCalls (sources.prefix .packageBody) s.frame s.signature.info = .continued outer →
    BodyFrame.readBody s.step (sources.prefix .packageBody) outer.globals outer.info = result →
    result.globals.position ≠ 0 →
    (physicalStep lib backing sources s.valid.1).read (lib.units.unitPrefix sources .packageBody).bytes
      result.globals result.info =
    Completion.run (MainPhysical.expression (.packed sources .packageBody)) s.calls
      (sources.prefix .packageBody) result.globals result.info
  workers : ∀ (s : Admission.Start (lib.context ambient storage) sources) c (result : CompletionResult),
    ScalarReader.Bridge.readCompletions c (lib.units.unitPrefix sources .packageBody).bytes
      (valid_body lib.units lib.unitSource s.valid) result.globals.position result.info s.names =
    ScalarReader.completions (sources.prefix .packageBody) result.globals.position result.info s.names

theorem comparison (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) (sources : Bundle) :
    Comparison lib ambient storage backing sources where
  lexical := StaticTasks.Native.Lexical.checked
  taskSpec := StaticTasks.Native.specification_checked
  taskBody := StaticTasks.Native.implementation_checked
  originals := original lib.units lib.unitSource
  declaration valid prior _ entered := declaration_iff lib storage backing prior valid entered
  signature := signature_iff lib.units lib.unitSource storage
  imported := signature_imported lib.units lib.unitSource storage
  names := names_eq lib.units lib.unitSource
  body s _ := body_eq lib ambient storage backing s
  ordinary s _ _ := ordinary_eq lib ambient storage backing s
  workers := workers_eq lib.units lib.unitSource

/-- The exact returned values for one scalar inventory, using the same
physical readers, storage and original slices at all six call sites. -/
structure Direct (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : WrapperStorage) (backing : ObjectStorage) {sources : Bundle}
    (a : Admission.Inventory (lib.context ambient storage) sources) : Prop where
  declaration : Declaration lib storage backing ambient sources a.original.first a.original.spec
  signature : Signature lib.units storage a.original.toStart a.original.toStart.signature
  imported : ∀ calls,
    ImportedSignature lib.units storage a.original.toStart calls a.original.toStart.signature
  names : ∀ c,
    ScalarReader.Bridge.readDeclarations c (lib.units.unitPrefix sources .packageSpecification).bytes
      a.original.toStart.frame.position a.original.toStart.signature.info = a.original.toStart.names
  body : BodyFrame.Native.implementation.eval (physicalStep lib backing sources a.original.valid.1)
    (lib.units.unitPrefix sources .packageBody).bytes a.original.outer.globals a.original.outer.info =
      a.original.protectedBody
  ordinary : (physicalStep lib backing sources a.original.valid.1).read
    (lib.units.unitPrefix sources .packageBody).bytes
    a.original.protectedBody.globals a.original.protectedBody.info = a.original.completed
  workers : ∀ c,
    ScalarReader.Bridge.readCompletions c (lib.units.unitPrefix sources .packageBody).bytes
      (valid_body lib.units lib.unitSource a.original.valid) a.original.completed.globals.position
      a.original.completed.info a.original.toStart.names = a.original.workers

theorem direct {lib : SourceLibraries} {ambient : ApplicationNative.Locals} {storage : WrapperStorage}
    {sources : Bundle} (a : Admission.Inventory (lib.context ambient storage) sources)
    (backing : ObjectStorage) : Direct lib ambient storage backing a := by
  let r := a.original
  have h := comparison lib ambient storage backing sources
  exact ⟨(h.declaration r.valid ambient r.first r.entered r.spec).mpr r.declared.symm,
    (h.signature r.toStart _).mpr rfl, fun calls => (h.imported r.toStart calls _).mpr rfl,
    h.names r.toStart,
    (h.body r.toStart r.outer r.bodyState r.started).trans r.read,
    (h.ordinary r.toStart r.outer r.protectedBody r.bodyState r.started r.read r.closed).trans r.ordinary,
    fun c => h.workers r.toStart c r.completed⟩

end Silver.Packages.ProtectedObjects.ScalarWorkers.Physical
