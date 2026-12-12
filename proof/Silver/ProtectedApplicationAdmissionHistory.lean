module

public import Silver.ApplicationPackageAdmissionHistory
public import Silver.ProtectedPackageReaders
public import Silver.ProtectedPackageInitializers
public import Silver.ProtectedPackageUnits
public import Silver.ProtectedPackageUnitOrigins

@[expose] public section

namespace Silver.ApplicationAdmission
open Compose ApplicationUnits ApplicationPackageBodies

namespace Current
open Packages.ProtectedObjects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers ScalarFunctions.ExpressionFunctions.PackageNative

attribute [local irreducible] Specification.readPackage Completion.run
  PackageReaders.completionCalls PackageReaders.unitCalls PackageReaders.readUnit
  MainPhysical.expression BodyFrame.readBodyWith

/-- The current original readers retain the caller's Main and budget interfaces.
Both body routes use the same complete recursive application completion. -/
noncomputable def packageReaders (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (calls : Calls) : Calls :=
  {calls with
    stateValid := ApplicationPackageFrames.stateValid
    packageSpecification := Specification.readPackage reader
    packageBody := PackageReaders.readUnit file length reader cells base ambient}

private theorem unitCalls_completion (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls) :
    {PackageReaders.unitCalls file length reader cells base with
      completionAt := (Completion.step (MainPhysical.expression file)
        (PackageReaders.completionCalls file length reader cells base)).read} =
      PackageReaders.unitCalls file length reader cells base := by
  unfold PackageReaders.unitCalls
  rfl

/-- The concrete original unit supplies its full history while the large
callback definitions remain opaque to its admission consumer. -/
theorem readUnit_history (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (text : Source) (exports : ParserState)
    (info : PackageBindings.Metadata)
    (accepted : (PackageReaders.readUnit file length reader cells base ambient text exports info).accepted = true) :
    Nonempty (PackageUnit.History (PackageReaders.unitCalls file length reader cells base)
      (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base)
      (MainPhysical.Application.unitLocals ambient text exports info)
      (PackageReaders.readUnit file length reader cells base ambient text exports info)) := by
  have ready : (PackageUnit.read (PackageReaders.unitCalls file length reader cells base)
      (MainPhysical.Application.unitLocals ambient text exports info)).accepted = true := by
    simpa only [PackageReaders.readUnit] using accepted
  have history := PackageUnit.read_history (PackageReaders.unitCalls file length reader cells base)
    (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base)
    (MainPhysical.Application.unitLocals ambient text exports info)
    (by rw [unitCalls_completion]; exact ready)
  rw [unitCalls_completion] at history
  simpa only [PackageReaders.readUnit] using history

/-- The original unit retains its incoming unit table on every accepted
route, independently of any Main callback. -/
theorem readUnit_units (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (text : Source) (exports : ParserState)
    (info : PackageBindings.Metadata)
    (accepted : (PackageReaders.readUnit file length reader cells base ambient text exports info).accepted = true) :
    (PackageReaders.readUnit file length reader cells base ambient text exports info).info.units = info.units := by
  obtain ⟨history⟩ := readUnit_history reader file length cells base ambient text exports info accepted
  exact history.units

/-- The accepted current route retains the initialized specification prefix,
the exact current unit history and its original Main handoff. -/
structure ParsedPackage (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (calls : Calls)
    (sources : Bundle) (result : AnalysisResult) where
  specification : SpecificationResult
  body : BodyResult
  specified : Specification.readPackage reader (sources.prefix .packageSpecification)
    {units := sources.units} = specification
  specificationAccepted : specification.exports.position ≠ 0
  bodyState : ApplicationPackageFrames.stateValid (sources.prefix .packageBody) specification.exports = true
  specificationHistory : Specification.PackageHistory reader (sources.prefix .packageSpecification)
    {units := sources.units} specification
  initialized : specificationHistory.origin.Initialized
  parsed : PackageReaders.readUnit file length reader cells base ambient
    (sources.prefix .packageBody) specification.exports specification.info = body
  bodyAccepted : body.accepted = true
  history : PackageUnit.History (PackageReaders.unitCalls file length reader cells base)
    (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base)
    (MainPhysical.Application.unitLocals ambient (sources.prefix .packageBody)
      specification.exports specification.info) body
  complete : PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ body.info = true
  mainState : ApplicationPackageFrames.stateValid (sources.pool.take sources.used) specification.exports = true
  main : calls.packageMain sources specification.exports body.info = result

/-- The final state table starts with the exact original initialized cells,
followed by the body objects in their actual declaration order. -/
theorem ParsedPackage.states {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result) :
    parsed.body.info.states = parsed.specification.info.states ++
      parsed.history.suffix.objects.map (fun row => stateDeclaration row.object) :=
  parsed.history.states

/-- The owner-absent accepted specification retains the ordinary reader
identity. This does not replace the current full completion in the body. -/
theorem ParsedPackage.ordinary_specification {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result)
    (absent : parsed.specification.info.protectedObject = {}) :
    ApplicationPackageDeclarations.readSpecification reader (sources.prefix .packageSpecification)
      {units := sources.units} = parsed.specification := by
  have same := Specification.accepted_ordinary reader (sources.prefix .packageSpecification)
    {units := sources.units} (by rw [parsed.specified]; exact parsed.specificationAccepted)
    (by rw [parsed.specified]; exact absent)
  exact same.symm.trans parsed.specified

/-- Protected cells are exactly the original component initializer results;
the current body appends its state declarations after that initialized prefix. -/
theorem ParsedPackage.private_states {reader file length cells base ambient calls sources result}
    (parsed : ParsedPackage reader file length cells base ambient calls sources result)
    (witness : Specification.PrivatePrefix reader (sources.prefix .packageSpecification)
      parsed.specificationHistory.entry parsed.specification)
    (declared : parsed.specificationHistory.origin = .declared witness) :
    parsed.body.info.states = witness.declaration.objects.map stateDeclaration ++
        parsed.history.suffix.objects.map (fun row => stateDeclaration row.object) ∧
      ∀ object ∈ witness.declaration.objects,
        ∃ frame info, Specification.ComponentInitialization reader
          (sources.prefix .packageSpecification) frame info object := by
  constructor
  · rw [parsed.states, witness.cells.1]
  · have initialized := parsed.initialized
    rw [declared] at initialized
    exact initialized

theorem AcceptedTrace.package_history {reader : BooleanElaboration.Native.Reader}
    {file : OriginalFile} {length : file.prefixBytes.length ≤ maxSourceLength}
    {cells : ArrayBindings.InitializerCells.Storage} {base : OrdinaryCalls}
    {ambient : ApplicationNative.Locals} {calls : Calls} {sources : Bundle} {result : AnalysisResult}
    (representable : sources.Representable)
    (trace : AcceptedTrace (packageReaders reader file length cells base ambient calls) sources result) :
    Nonempty (ParsedPackage reader file length cells base ambient
      (packageReaders reader file length cells base ambient calls) sources result) := by
  obtain ⟨specification, body, specified, specAccepted, bodyState, parsed, bodyAccepted, complete, mainState, main, _⟩ := trace.readers
  have specificationRead : Specification.readPackage reader (sources.prefix .packageSpecification)
      {units := sources.units} = specification := specified
  have bodyRead : PackageReaders.readUnit file length reader cells base ambient
      (sources.prefix .packageBody) specification.exports specification.info = body := parsed
  have valid : sources.Valid := ⟨representable, trace.layout⟩
  have origin : ∃ history : Specification.PackageHistory reader (sources.prefix .packageSpecification)
      {units := sources.units} specification, history.origin.Initialized := by
    rw [← specificationRead]
    exact Specification.readPackage_initialized reader
      (ApplicationPackageDeclarations.specification_prefix_valid sources valid .packageSpecification)
      {units := sources.units} (ApplicationPackageDeclarations.specification_seed_typed sources representable)
      rfl rfl (by rwa [specificationRead])
  obtain ⟨specificationHistory, initialized⟩ := origin
  have history : Nonempty (PackageUnit.History (PackageReaders.unitCalls file length reader cells base)
      (MainPhysical.expression file) (PackageReaders.completionCalls file length reader cells base)
      (MainPhysical.Application.unitLocals ambient (sources.prefix .packageBody)
        specification.exports specification.info) body) := by
    rw [← bodyRead]
    exact readUnit_history reader file length cells base ambient
      (sources.prefix .packageBody) specification.exports specification.info
      (by rwa [bodyRead])
  obtain ⟨history⟩ := history
  exact ⟨⟨specification, body, specificationRead, specAccepted, bodyState, specificationHistory, initialized,
    bodyRead, bodyAccepted, history, complete, mainState, main⟩⟩

theorem analyzed_package_history (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (calls : Calls) (sources : Bundle)
    (representable : sources.Representable)
    (accepted : (analyzeApplication (packageReaders reader file length cells base ambient calls) sources).accepted = true) :
    Nonempty (ParsedPackage reader file length cells base ambient
      (packageReaders reader file length cells base ambient calls) sources
      (analyzeApplication (packageReaders reader file length cells base ambient calls) sources)) :=
  AcceptedTrace.package_history representable (analyzeApplication_trace accepted)

end Current

end Silver.ApplicationAdmission
