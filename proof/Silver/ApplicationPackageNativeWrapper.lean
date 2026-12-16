module

public import Silver.ApplicationPackageNativeWrapperCalls

@[expose] public section

namespace Silver.ApplicationPackageSourceBridge.InterpretedSource
open Compose Compose.Expressions ApplicationUnits ApplicationPackageDeclarations ApplicationPackageBodies
open ApplicationAdmission

variable {specification implementation scalarSpec packageSpec : List String}
variable (source : InterpretedSource specification implementation scalarSpec packageSpec)
set_option backward.dsimp.instances true

def wrapperFunctions (mainOther : ApplicationPackageMain.Calls) (storage : WrapperStorage)
    (analysis : Bundle → AnalysisResult) : ApplicationNative.Calls ApplicationAdmission.Native.Fn
  | _, .sourcesValid => source.units.valid
  | _, .allowedSource => fun text => Silver.Expressions.allowedBody.evalWith
      (Output.Expressions.memberCalls source.outputCalls source.output) {text}
  | _, .normalized => source.output.normalize
  | _, .unitSource => fun sources kind => (source.units.unitSource sources kind).bytes
  | _, .prefix => fun sources kind => (source.units.unitPrefix sources kind).bytes
  | _, .stateValid => source.nativeState storage
  | _, .noName => {}
  | _, .hasMainDeclaration => fun text => source.completion.objects.names.shared.packages.hasMainDeclaration
      (ApplicationPackageNames.metadataText text)
  | _, .completeMetadata => fun text => source.completion.objects.names.shared.packages.completeMetadata
      (ApplicationPackageNames.metadataText text)
  | _, .functionsValid => source.completion.objects.names.validity.functions.validMetadata
  | _, .entryFree => ApplicationPackageNames.entryFree
  | _, .proceduresValid => source.completion.objects.names.validity.procedures.validMetadata
  | _, .packageMain => source.nativeMain mainOther storage
  | _, .analyzeApplication | _, .analyzeModel | _, .analyze => analysis

/-- The call dictionary of Analyze_Application. Its command tree contains no
call back to Analyze_Application or its selectors, as exposed by analyzeBody_control. -/
noncomputable def nativeCallees (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (storage : WrapperStorage) : ApplicationAdmission.Native.Callees where
  function := source.wrapperFunctions mainOther storage (fun _ => invalidAnalysis)
  chargeUnit := source.nativeCharge storage
  packageSpecification := source.nativeSpecification reader storage
  packageBody := source.nativeUnit reader storage

private theorem result_guards (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {sources : Bundle} (valid : sources.Valid)
    (exports : ParserState) (framed : ReaderFrame (ApplicationPackageMain.textOf sources) exports)
    (info : PackageBindings.Metadata) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (ApplicationPackageMain.textOf sources)) info = true) :
    let result := (source.model reader mainOther other).packageMain sources exports info
    Native.checkedResult (source.nativeCallees reader mainOther storage) sources result =
      Native.checkedResult (Native.modelCallees (source.model reader mainOther other)) sources result := by
  let result := ApplicationPackageMain.packageMainAt (source.main.model mainOther) sources exports info
  let text := sources.pool.take sources.used
  let actual := source.nativeCallees reader mainOther storage
  let modeled := Native.modelCallees (source.model reader mainOther other)
  change Native.checkedResult actual sources result = Native.checkedResult modeled sources result
  by_cases accepted : result.accepted = true
  · have tables := ApplicationPackageMain.packageMainAt_tables (calls := source.main.model mainOther)
      (sources := sources) (exports := exports) (info := info) accepted
    have declarations := (source.main.declarations.declarations_frame (source.main.bodyCalls mainOther)
      valid exports framed info typed complete).2
    have record := FunctionDeclarationNative.native_state_record text (ApplicationPackageMain.textOf_valid valid) _ declarations
    have functions : FunctionBindings.Native.MetadataType result.mainFunctions := by
      rw [show result.mainFunctions = _ from tables.2.1]
      exact record.functions
    have procedures : ProcedureBindings.Native.MetadataType result.mainProcedures := by
      rw [show result.mainProcedures = _ from tables.2.2]
      exact record.procedures
    have completeEq : actual.function _ .completeMetadata text result.packageInfo =
        modeled.function _ .completeMetadata text result.packageInfo := source.complete_guard text result.packageInfo
    have noNameEq : actual.function _ .noName = modeled.function _ .noName := rfl
    have mainDeclarationEq : actual.function _ .hasMainDeclaration text result.packageInfo =
        modeled.function _ .hasMainDeclaration text result.packageInfo :=
      PackageBindings.Native.interpreted_hasMainDeclaration source.completion.objects.names.shared.packages
        source.completion.objects.names.shared.packagePrimitives source.completion.objects.names.shared.packageEquations
        (ApplicationPackageNames.metadataText text) result.packageInfo
    have functionsEq : actual.function _ .functionsValid text result.mainFunctions =
        modeled.function _ .functionsValid text result.mainFunctions :=
      source.functions_guard text (ApplicationPackageMain.textOf_valid valid) result.mainFunctions functions
    have proceduresEq : actual.function _ .proceduresValid text result.mainProcedures =
        modeled.function _ .proceduresValid text result.mainProcedures :=
      source.procedures_guard text (ApplicationPackageMain.textOf_valid valid) result.mainProcedures procedures
    have entryFreeEq : actual.function _ .entryFree text result.packageInfo =
        modeled.function _ .entryFree text result.packageInfo := rfl
    dsimp only [Native.checkedResult]
    rw [noNameEq, mainDeclarationEq, completeEq, functionsEq, proceduresEq, entryFreeEq]
  · have failed := Bool.eq_false_iff.mpr accepted
    simp only [Native.checkedResult, failed, Bool.not_false, Bool.true_or, ↓reduceIte]

private theorem after_unit (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {sources : Bundle} (valid : sources.Valid)
    (exports : ParserState) (typedExports : ApplicationPackageFrames.StateType exports)
    (imports : ApplicationPackageFrames.ValidityNative.ImportedTypes exports)
    (body : BodyResult) (typedBody : body.accepted = true → body.info.Typed) :
    Native.afterUnit (source.nativeCallees reader mainOther storage) sources exports body =
      Native.afterUnit (Native.modelCallees (source.model reader mainOther other)) sources exports body := by
  let actual := source.nativeCallees reader mainOther storage
  let modeled := Native.modelCallees (source.model reader mainOther other)
  let text := sources.pool.take sources.used
  have completeEq : actual.function _ .completeMetadata text body.info = modeled.function _ .completeMetadata text body.info :=
    source.complete_guard text body.info
  have stateEq : actual.function _ .stateValid text exports = modeled.function _ .stateValid text exports :=
    source.nativeState_eq reader mainOther other storage (ApplicationPackageMain.textOf_valid valid) exports imports
  change Native.afterUnit actual sources exports body = Native.afterUnit modeled sources exports body
  dsimp only [Native.afterUnit]
  rw [completeEq, stateEq]
  split
  · rfl
  · rename_i passed
    have guards := Bool.eq_false_iff.mpr passed
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at guards
    have framed : ReaderFrame text exports := ⟨typedExports, guards.2⟩
    have typed := typedBody guards.1.1
    have mainEq : actual.function _ .packageMain sources exports body.info =
        modeled.function _ .packageMain sources exports body.info :=
      source.nativeMain_eq reader mainOther other storage valid exports framed body.info typed guards.1.2
    rw [mainEq]
    exact source.result_guards reader mainOther other storage valid exports framed body.info typed guards.1.2

private theorem after_specification (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {sources : Bundle} (valid : sources.Valid) :
    let specification := readSpecification reader (sources.prefix .packageSpecification) {units := sources.units}
    Native.afterSpecification (source.nativeCallees reader mainOther storage) sources specification =
      Native.afterSpecification (Native.modelCallees (source.model reader mainOther other)) sources specification := by
  let seed : PackageBindings.Metadata := {units := sources.units}
  let specText := sources.prefix .packageSpecification
  let bodyText := sources.prefix .packageBody
  let spec := readSpecification reader specText seed
  let actual := source.nativeCallees reader mainOther storage
  let modeled := Native.modelCallees (source.model reader mainOther other)
  have specValid := (source.nativePrefix sources valid .packageSpecification).2.2
  have bodyPrefix := source.nativePrefix sources valid .packageBody
  have bodyValid := bodyPrefix.2.2
  have specified := readSpecification_typed reader specValid seed (specification_seed_typed sources valid.1)
  have imported := specified.2.imported_types specValid
  have prefixEq : actual.function _ .prefix sources .packageBody = bodyText :=
    congrArg ApplicationUnits.Native.SourceValue.bytes bodyPrefix.1
  have stateEq : actual.function _ .stateValid bodyText spec.exports = modeled.function _ .stateValid bodyText spec.exports :=
    source.nativeState_eq reader mainOther other storage bodyValid spec.exports imported
  change Native.afterSpecification actual sources spec = Native.afterSpecification modeled sources spec
  dsimp only [Native.afterSpecification]
  rw [prefixEq, stateEq]
  change (if decide (spec.exports.position = 0) || !(modeled.function _ .stateValid bodyText spec.exports) then _ else _) =
    (if decide (spec.exports.position = 0) || !(modeled.function _ .stateValid bodyText spec.exports) then _ else _)
  split
  · rfl
  · rename_i passed
    have guards := Bool.eq_false_iff.mpr passed
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at guards
    have framed : ReaderFrame bodyText spec.exports := ⟨specified.2.typed, guards.2⟩
    have retained : spec.info.units = sources.units := readSpecification_units reader specText seed
    have cursor : ValidCursor bodyText (spec.info.units .packageBody).first := by
      rw [retained]
      have extent := sources.prefix_length valid .packageBody
      have span := sources.span_bounds valid .packageBody
      change (sources.units .packageBody).first ≤ (sources.prefix .packageBody).length + 1
      omega
    have unitEq : actual.packageBody bodyText spec.exports spec.info = modeled.packageBody bodyText spec.exports spec.info :=
      source.nativeUnit_eq reader mainOther other storage bodyValid spec.exports framed spec.info specified.1 cursor
    rw [unitEq]
    apply source.after_unit reader mainOther other storage valid spec.exports specified.2.typed imported
    exact readBody_accepted_typed source.completion reader bodyValid spec.exports framed spec.info specified.1

private theorem after_charges (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {sources : Bundle} (valid : sources.Valid) :
    Native.afterCharges (source.nativeCallees reader mainOther storage) sources =
      Native.afterCharges (Native.modelCallees (source.model reader mainOther other)) sources := by
  let actual := source.nativeCallees reader mainOther storage
  let modeled := Native.modelCallees (source.model reader mainOther other)
  let text := sources.prefix .packageSpecification
  let seed : PackageBindings.Metadata := {units := sources.units}
  have prefixValue := source.nativePrefix sources valid .packageSpecification
  have prefixEq : actual.function _ .prefix sources .packageSpecification = text :=
    congrArg ApplicationUnits.Native.SourceValue.bytes prefixValue.1
  have specificationEq : actual.packageSpecification text seed = readSpecification reader text seed :=
    source.nativeSpecification_eq reader mainOther other storage prefixValue.2.2 seed
  change Native.afterCharges actual sources = Native.afterCharges modeled sources
  unfold Native.afterCharges
  rw [prefixEq, specificationEq]
  exact source.after_specification reader mainOther other storage valid

private theorem charges (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {sources : Bundle} (valid : sources.Valid)
    (left right : Nat → AnalysisResult) (same : ∀ remaining, remaining ≤ maxConcatenations → left remaining = right remaining)
    (kinds : List UnitKind) (remaining : Nat) (bounded : remaining ≤ maxConcatenations) :
    Native.chargeThen (source.nativeCallees reader mainOther storage) sources left kinds remaining =
      Native.chargeThen (Native.modelCallees (source.model reader mainOther other)) sources right kinds remaining := by
  let actual := source.nativeCallees reader mainOther storage
  let modeled := Native.modelCallees (source.model reader mainOther other)
  induction kinds generalizing remaining with
  | nil => exact same remaining bounded
  | cons kind rest ih =>
    let text := sources.unitSource kind
    have slices := source.normalizedUnit sources valid kind
    have normalized : actual.function _ .normalized (actual.function _ .unitSource sources kind) = text :=
      congrArg ApplicationUnits.Native.SourceValue.bytes slices.2.1
    have charged : actual.chargeUnit text remaining = source.budget.reader text remaining :=
      source.nativeCharge_eq reader mainOther other storage slices.2.2 remaining
    have bound := (source.budget.complete_contract text slices.2.2 remaining bounded (storage.charge text remaining)).2.1
    change Native.chargeThen actual sources left (kind :: rest) remaining =
      Native.chargeThen modeled sources right (kind :: rest) remaining
    simp only [Native.chargeThen, normalized, charged]
    change (if !(source.budget.reader text remaining).accepted then _ else _) =
      (if !(source.budget.reader text remaining).accepted then _ else _)
    split
    · rfl
    · exact ih _ bound

/-- The certified Analyze_Application tree executes the original callee results
on every representable Bundle, including malformed layouts and rejected readers. -/
theorem native_analysis (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable) :
    Native.analyzeBody.eval (source.nativeCallees reader mainOther storage) locals =
      analyzeApplication (source.model reader mainOther other) (locals .bundle "sources") := by
  let sources := locals .bundle "sources"
  let actual := source.nativeCallees reader mainOther storage
  let modeled := Native.modelCallees (source.model reader mainOther other)
  rw [← Native.analyzeBody_meaning (source.model reader mainOther other) locals]
  rw [Native.analyzeBody_control, Native.analyzeBody_control]
  change Native.wrapperControl actual sources = Native.wrapperControl modeled sources
  have layoutEq : actual.function _ .sourcesValid sources = decide sources.Layout := source.unit_guard sources represented
  have alphabetEq : actual.function _ .allowedSource (sources.pool.take sources.used) =
      modeled.function _ .allowedSource (sources.pool.take sources.used) :=
    (source.outputSource.allowed (sources.pool.take sources.used)).symm
  unfold Native.wrapperControl
  rw [layoutEq, alphabetEq]
  change (if !(decide sources.Layout) || !(modeled.function _ .allowedSource (sources.pool.take sources.used)) then _ else _) =
    (if !(decide sources.Layout) || !(modeled.function _ .allowedSource (sources.pool.take sources.used)) then _ else _)
  split
  · rfl
  · rename_i passed
    have guards := Bool.eq_false_iff.mpr passed
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at guards
    have valid : sources.Valid := ⟨represented, guards.1⟩
    exact source.charges reader mainOther other storage valid _ _
      (fun _ _ => source.after_charges reader mainOther other storage valid) _ _ (Nat.le_refl _)

theorem native_modelCallees (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable) :
    Native.analyzeBody.eval (source.nativeCallees reader mainOther storage) locals =
      Native.analyzeBody.eval (Native.modelCallees (source.calls reader mainOther other)) locals :=
  (source.native_analysis reader mainOther other storage locals represented).trans
    (source.analysis reader mainOther other locals represented).symm

/-- Dispatch the public selectors to their checked expression trees, with
Analyze_Application itself evaluated using the composed native procedure slots. -/
noncomputable def profileFunctions (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (storage : WrapperStorage) (prior : ApplicationNative.Locals) : ApplicationNative.Calls Native.Fn :=
  let input := fun sources => prior.set .bundle "sources" sources
  let analyze := fun sources => Native.analyzeBody.eval (source.nativeCallees reader mainOther storage) (input sources)
  let functions := source.wrapperFunctions mainOther storage analyze
  fun ty symbol => match symbol with
    | .analyzeModel => fun sources => Native.analyzeModelBody.eval functions (input sources)
    | .analyze => fun sources => Native.analyzeAliasBody.eval functions (input sources)
    | other => functions ty other

theorem native_aliases (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable) :
    let functions := source.profileFunctions reader mainOther storage locals
    let result := analyzeApplication (source.model reader mainOther other) (locals .bundle "sources")
    Native.analyzeModelBody.eval functions locals = result ∧ Native.analyzeAliasBody.eval functions locals = result ∧
      Native.memberBody.eval functions locals = result.accepted ∧ Native.acceptsBody.eval functions locals = result.accepted := by
  have same := source.native_analysis reader mainOther other storage
    (locals.set .bundle "sources" (locals .bundle "sources")) represented
  exact ⟨same, same, congrArg AnalysisResult.accepted same, congrArg AnalysisResult.accepted same⟩

end Silver.ApplicationPackageSourceBridge.InterpretedSource
