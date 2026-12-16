module

public import Silver.ScalarInitializerApplicationBoundary
public import Silver.ScalarInitializerApplicationScratch
public import Silver.ApplicationPackageDeclarationsReaderExecution
public import Silver.ApplicationPackageProcedureStorage
public import Silver.ApplicationUnitsEquations

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose ApplicationAdmission ApplicationUnits ApplicationPackageDeclarations
open ApplicationPackageSourceBridge (WrapperStorage)
open ApplicationPackageSourceBridge.InterpretedSource (returnedValue returnedValue_eq)

namespace PackedNative

/-- Observe the out parameters of the original charge procedure. Its executed
command tree determines a unique result whenever the wrapper calls it. -/
noncomputable def charge (outer : OuterReaders) (storage : WrapperStorage)
    (text : Source) (remaining : Nat) : ChargeResult :=
  returnedValue (fun result => Charge.body.Exec outer.chargeCalls
    (Charge.inputLocals (storage.charge text remaining) text remaining)
    (fun after => result = Charge.output after)) ⟨remaining, false⟩

theorem charge_eq (outer : OuterReaders) (storage : WrapperStorage)
    (text : Source) (valid : Compose.Expressions.ValidText text) (remaining : Nat) :
    charge outer storage text remaining = chargeUnit text remaining :=
  returnedValue_eq _ _ _ (Charge.imported_reader_exec outer.chargeCalls outer.chargeEquations
    text valid remaining (storage.charge text remaining))

/-- Execute the specification reader with the actual signature procedure and
arbitrary caller backing. Both accepted and rejected outputs are observed. -/
noncomputable def specification (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    (text : Source) (info : PackageBindings.Metadata) : ApplicationAdmission.SpecificationResult :=
  returnedValue (fun result => SpecificationNative.body.Exec
    (SpecificationNative.functions (modelSpecificationCalls reader))
    {storage.procedures with signature := readSignature} storage.specificationBacking
    (SpecificationNative.inputLocals storage.specification text info)
    (fun after => result = SpecificationNative.projectResult after)) ⟨info, Compose.invalidState⟩

theorem specification_eq (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    (text : Source) (info : PackageBindings.Metadata) :
    specification reader storage text info = readSpecification reader text info :=
  returnedValue_eq _ _ _ (specification_reader_exec reader storage.procedures storage.specificationBacking
    storage.specification text info)

/-- Read the native loop's actual return store, including partial metadata on
failure. Each call installs its own Text, Exports and Info. -/
noncomputable def unit (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (represented : sources.Representable) (storage : WrapperStorage)
    (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) : BodyResult :=
  let calls := imports.unit reader (.packed sources .packageBody) (bodyLength represented)
  let locals := unitLocals storage.unit text exports info
  ((ApplicationPackageUnit.Native.body.eval (ApplicationPackageUnit.Native.modelFunctions calls)
    (ApplicationPackageUnit.Native.modelProcedures calls) ((locals .source "text").length + 2) locals).map
    ApplicationPackageUnit.Native.observed).getD ⟨info, false⟩

theorem unit_eq (imports : Imports) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (represented : sources.Representable) (storage : WrapperStorage)
    (ambient : ApplicationNative.Locals) (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) :
    unit imports reader sources represented storage text exports info =
      (imports.wrapper reader sources represented ambient).packageBody text exports info := by
  dsimp only [unit]
  rw [(unit_total imports reader (.packed sources .packageBody) (bodyLength represented)
    (unitLocals storage.unit text exports info)).choose_spec]
  exact imports.readUnit_scratch reader _ _ storage.unit ambient text exports info

def validState (storage : WrapperStorage) (text : Source) (frame : ParserState) : Bool :=
  ApplicationPackageFrames.ValidityNative.validStateBody.eval ApplicationPackageFrames.ValidityNative.modelCalls
    ((storage.state.set .source "text" text).set .state "state" frame)

private theorem validState_eq (storage : WrapperStorage) (text : Source) (frame : ParserState) :
    validState storage text frame = ApplicationPackageFrames.stateValid text frame := by
  exact ApplicationPackageFrames.ValidityNative.validState_meaning _

/-- The function slots follow the original Analyze_Application tree. Only its
public alias dispatcher calls the analysis slots themselves. -/
noncomputable def functions (outer : OuterReaders) (base : Imports) (units : ApplicationUnits.Native.Calls)
    (storage : WrapperStorage) (analyze : Bundle → AnalysisResult) : ApplicationNative.Calls Native.Fn
  | _, .sourcesValid => units.valid
  | _, .allowedSource => fun text => Silver.Expressions.allowedBody.evalWith
      (Output.Expressions.memberCalls outer.outputCalls outer.output) {text}
  | _, .normalized => outer.output.normalize
  | _, .unitSource => fun sources kind => (units.unitSource sources kind).bytes
  | _, .prefix => fun sources kind => (units.unitPrefix sources kind).bytes
  | _, .stateValid => validState storage
  | _, .noName => {}
  | _, .hasMainDeclaration => fun text => PackageBindings.Native.modelCalls.hasMainDeclaration
      (ApplicationPackageNames.metadataText text)
  | _, .completeMetadata => fun text => PackageBindings.Native.modelCalls.completeMetadata
      (ApplicationPackageNames.metadataText text)
  | _, .functionsValid => FunctionBindings.Native.modelCalls.validMetadata
  | _, .entryFree => ApplicationPackageNames.entryFree
  | _, .proceduresValid => ProcedureBindings.Native.modelCalls.validMetadata
  | _, .packageMain => fun sources exports info => PackageMain.invoke
      (packedCalls base.main sources exports info) storage.main sources exports info
  | _, .analyzeApplication | _, .analyzeModel | _, .analyze => analyze

noncomputable def callees (outer : OuterReaders) (base : Imports) (units : ApplicationUnits.Native.Calls)
    (reader : BooleanElaboration.Native.Reader) (sources : Bundle) (represented : sources.Representable)
    (storage : WrapperStorage) : Native.Callees where
  function := functions outer base units storage (fun _ => invalidAnalysis)
  chargeUnit := charge outer storage
  packageSpecification := specification reader storage
  packageBody := unit (outer.install base) reader sources represented storage

private theorem after_charges (outer : OuterReaders) (base : Imports) (units : ApplicationUnits.Native.Calls)
    (source : ApplicationUnits.InterpretedSource units) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (ambient : ApplicationNative.Locals) :
    let actual := callees outer base units reader sources valid.1 storage
    let modeled := Native.modelCallees ((outer.install base).wrapper reader sources valid.1 ambient)
    Native.afterCharges actual sources = Native.afterCharges modeled sources := by
  let imports := outer.install base
  let actual := callees outer base units reader sources valid.1 storage
  let modeled := Native.modelCallees (imports.wrapper reader sources valid.1 ambient)
  have prefixValue (kind : UnitKind) :
      actual.function _ .prefix sources kind = modeled.function _ .prefix sources kind :=
    congrArg ApplicationUnits.Native.SourceValue.bytes (ApplicationUnits.interpreted_prefix units source sources valid kind)
  have spec (text info) : actual.packageSpecification text info = modeled.packageSpecification text info :=
    specification_eq reader storage text info
  have body (text exports info) : actual.packageBody text exports info = modeled.packageBody text exports info :=
    unit_eq imports reader sources valid.1 storage ambient text exports info
  have state (text exports) : actual.function _ .stateValid text exports = modeled.function _ .stateValid text exports :=
    validState_eq storage text exports
  have main (exports info) :
      actual.function _ .packageMain sources exports info = modeled.function _ .packageMain sources exports info := by
    change PackageMain.invoke (packedCalls base.main sources exports info) storage.main sources exports info =
      PackageMain.invoke (packedCalls base.main sources exports info) ambient sources exports info
    simp only [PackageMain.invoke_result]
  have metadata (text info) : actual.function _ .completeMetadata text info = modeled.function _ .completeMetadata text info := rfl
  have finish (result) : Native.checkedResult actual sources result = Native.checkedResult modeled sources result := rfl
  change Native.afterCharges actual sources = Native.afterCharges modeled sources
  simp only [Native.afterCharges, Native.afterSpecification, Native.afterUnit, prefixValue, spec, body, state, main, metadata, finish]

private theorem charge_units (outer : OuterReaders) (base : Imports) (units : ApplicationUnits.Native.Calls)
    (source : ApplicationUnits.InterpretedSource units) (reader : BooleanElaboration.Native.Reader)
    (sources : Bundle) (valid : sources.Valid) (storage : WrapperStorage) (ambient : ApplicationNative.Locals)
    (kinds : List UnitKind) (remaining : Nat) :
    let actual := callees outer base units reader sources valid.1 storage
    let modeled := Native.modelCallees ((outer.install base).wrapper reader sources valid.1 ambient)
    Native.chargeThen actual sources (fun _ => Native.afterCharges actual sources) kinds remaining =
      Native.chargeThen modeled sources (fun _ => Native.afterCharges modeled sources) kinds remaining := by
  let actual := callees outer base units reader sources valid.1 storage
  let modeled := Native.modelCallees ((outer.install base).wrapper reader sources valid.1 ambient)
  induction kinds generalizing remaining with
  | nil => exact after_charges outer base units source reader sources valid storage ambient
  | cons kind rest ih =>
    let text := sources.unitSource kind
    have extent := sources.unitSource_length valid kind
    have span := sources.span_bounds valid kind
    have capacity := valid.1.2.1
    have domain : Compose.Expressions.ValidText text := by
      change 0 < (sources.unitSource kind).length ∧ (sources.unitSource kind).length ≤ maxSourceLength
      constructor <;> omega
    have slice : actual.function _ .normalized (actual.function _ .unitSource sources kind) = text := by
      change outer.output.normalize (units.unitSource sources kind).bytes = text
      rw [ApplicationUnits.interpreted_unitSource units source sources valid kind]
      exact outer.outputSource.normalize text domain.2
    have charged : actual.chargeUnit text remaining = modeled.chargeUnit text remaining :=
      charge_eq outer storage text domain remaining
    change (if !(actual.chargeUnit (actual.function _ .normalized (actual.function _ .unitSource sources kind)) remaining).accepted
      then invalidAnalysis else _) = (if !(modeled.chargeUnit text remaining).accepted then invalidAnalysis else _)
    rw [slice, charged]
    split
    · rfl
    · exact ih _

/-- Evaluate the typed native application wrapper with its own procedure
return stores and unit slices. The equality covers every representable bundle
and every initial store, including every rejecting branch. -/
theorem analyze (outer : OuterReaders) (base : Imports) (units : ApplicationUnits.Native.Calls)
    (source : ApplicationUnits.InterpretedSource units) (reader : BooleanElaboration.Native.Reader)
    (locals : ApplicationNative.Locals) (represented : (locals .bundle "sources").Representable) (storage : WrapperStorage) :
    let sources := locals .bundle "sources"
    Native.analyzeBody.eval (callees outer base units reader sources represented storage) locals =
      Native.analyzeBody.eval (Native.modelCallees ((outer.install base).wrapper reader sources represented locals)) locals := by
  let sources := locals .bundle "sources"
  let actual := callees outer base units reader sources represented storage
  let modeled := Native.modelCallees ((outer.install base).wrapper reader sources represented locals)
  dsimp only
  rw [Native.analyzeBody_control, Native.analyzeBody_control]
  change Native.wrapperControl actual sources = Native.wrapperControl modeled sources
  have layout : actual.function _ .sourcesValid sources = decide sources.Layout := by
    change units.valid sources = decide sources.Layout
    rw [source.valid sources represented, ApplicationUnits.validBody_meaning]
  have alphabet : actual.function _ .allowedSource (sources.pool.take sources.used) =
      modeled.function _ .allowedSource (sources.pool.take sources.used) :=
    (outer.outputSource.allowed _).symm
  unfold Native.wrapperControl
  rw [layout, alphabet]
  change (if !(decide sources.Layout) || !(modeled.function _ .allowedSource (sources.pool.take sources.used))
    then invalidAnalysis else _) = (if !(decide sources.Layout) || !(modeled.function _ .allowedSource (sources.pool.take sources.used))
    then invalidAnalysis else _)
  split
  · rfl
  · rename_i passed
    have guards := Bool.eq_false_iff.mpr passed
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at guards
    exact charge_units outer base units source reader sources ⟨represented, guards.1⟩ storage locals _ _

/-- The four public selectors share the same original Analyze_Application
execution. The fallback concerns mathematical records outside the native
Bundle representation. -/
noncomputable def publicFunctions (outer : OuterReaders) (base : Imports) (units : ApplicationUnits.Native.Calls)
    (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage) (ambient : ApplicationNative.Locals) :
    ApplicationNative.Calls Native.Fn := by
  classical
  let input := fun sources => ambient.set .bundle "sources" sources
  let result := fun sources : Bundle => if represented : sources.Representable then
    Native.analyzeBody.eval (callees outer base units reader sources represented storage) (input sources)
    else invalidAnalysis
  let baseFunctions := functions outer base units storage result
  exact fun ty symbol => match symbol with
    | .analyzeModel => fun sources => Native.analyzeModelBody.eval baseFunctions (input sources)
    | .analyze => fun sources => Native.analyzeAliasBody.eval baseFunctions (input sources)
    | other => baseFunctions ty other

theorem aliases (outer : OuterReaders) (base : Imports) (units : ApplicationUnits.Native.Calls)
    (source : ApplicationUnits.InterpretedSource units) (reader : BooleanElaboration.Native.Reader)
    (ambient : ApplicationNative.Locals) (represented : (ambient .bundle "sources").Representable)
    (storage : WrapperStorage) :
    let sources := ambient .bundle "sources"
    let locals := ambient.set .bundle "sources" sources
    let answer := Native.analyzeBody.eval
      (Native.modelCallees ((outer.install base).wrapper reader sources represented locals)) locals
    let dispatch := publicFunctions outer base units reader storage ambient
    Native.analyzeModelBody.eval dispatch ambient = answer ∧ Native.analyzeAliasBody.eval dispatch ambient = answer ∧
      Native.memberBody.eval dispatch ambient = answer.accepted ∧ Native.acceptsBody.eval dispatch ambient = answer.accepted := by
  classical
  let sources := ambient .bundle "sources"
  let locals := ambient.set .bundle "sources" sources
  let actual := Native.analyzeBody.eval (callees outer base units reader sources represented storage) locals
  have same := analyze outer base units source reader locals represented storage
  have selected : (if represented : sources.Representable then
      Native.analyzeBody.eval (callees outer base units reader sources represented storage) locals else invalidAnalysis) = actual :=
    dite_eq_left represented
  exact ⟨selected.trans same, selected.trans same, congrArg AnalysisResult.accepted (selected.trans same),
    congrArg AnalysisResult.accepted (selected.trans same)⟩

end PackedNative
end Silver.ScalarFunctions.Initializers.MainPhysical.Application
