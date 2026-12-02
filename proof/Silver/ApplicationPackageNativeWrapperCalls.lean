module

public import Silver.ApplicationPackageNativeWrapperSignature

@[expose] public section

namespace Silver.ApplicationPackageSourceBridge
open Compose Compose.Expressions ApplicationNative ApplicationUnits
open ApplicationAdmission ApplicationPackageDeclarations ApplicationPackageBodies

/-- Uninitialized locals and inactive table cells for the called procedures.
None of these values carries a predicate about the source or a parser result. -/
structure WrapperStorage where
  charge : Source → Nat → Compose.Expressions.Locals
  specification : ApplicationNative.Locals
  specificationBacking : Control.Backing
  signature : ApplicationNative.Locals
  signatureBacking : Control.Backing
  assertions : SignatureNative.Calls
  procedures : ApplicationPackageProcedure.ProcedureCalls
  unit : ApplicationNative.Locals
  main : ApplicationNative.Locals
  state : ApplicationNative.Locals

instance : Inhabited WrapperStorage where
  default :=
    let locals : ApplicationNative.Locals := fun ty _ => ty.default
    let cells : Control.Backing := ⟨fun _ _ => {}, fun _ _ => {}, fun _ _ => {}⟩
    { charge := fun _ _ ty _ => ty.default
      specification := locals, specificationBacking := cells
      signature := locals, signatureBacking := cells
      assertions := ⟨modelSignatureCalls, fun _ _ => false, fun _ _ => false⟩
      procedures := ⟨readSignature, appendFormal, fun _ globals info => ⟨globals, info⟩⟩
      unit := locals, main := locals, state := locals }

namespace InterpretedSource
variable {specification implementation scalarSpec packageSpec : List String}
variable (source : InterpretedSource specification implementation scalarSpec packageSpec)

set_option backward.dsimp.instances true

/-- Read an out-parameter observation from the native execution relation.
The callee contracts below prove existence and uniqueness on the reached domains. -/
noncomputable def returnedValue {α : Type} (returns : α → Prop) (fallback : α) : α := by
  classical
  exact if existsReturn : ∃ value, returns value then existsReturn.choose else fallback

private theorem returnedValue_eq {α : Type} (returns : α → Prop) (fallback value : α)
    (determined : ∀ result, returns result ↔ result = value) :
    returnedValue returns fallback = value := by
  have existsReturn : ∃ result, returns result := ⟨value, (determined value).mpr rfl⟩
  unfold returnedValue
  rw [dite_eq_left existsReturn]
  exact (determined _).mp existsReturn.choose_spec

noncomputable def nativeCharge (storage : WrapperStorage) (text : Source) (remaining : Nat) : ChargeResult :=
  returnedValue (fun result => Charge.body.Exec source.budget.calls
    (Charge.inputLocals (storage.charge text remaining) text remaining)
    (fun after => result = Charge.output after)) ⟨remaining, false⟩

theorem nativeCharge_eq (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {text : Source} (valid : ValidText text)
    (remaining : Nat) :
    source.nativeCharge storage text remaining = (source.calls reader mainOther other).chargeUnit text remaining :=
  returnedValue_eq _ _ _ (source.charge_call reader mainOther other text valid remaining (storage.charge text remaining))

noncomputable def nativeSignature (storage : WrapperStorage) (text : Source) (outer : ParserState)
    (info : PackageBindings.Metadata) (completing : Bool) : SignatureResult :=
  returnedValue (fun result => SignatureNative.body.Exec
    ({storage.assertions with base := source.completion.objects.names.signatureValidity modelSignatureCalls} : SignatureNative.Calls).get
    {storage.procedures with appendFormal := source.completion.routine.appendFormal} storage.signatureBacking
    (SignatureNative.inputLocals storage.signature text outer info completing)
    (fun after => result = SignatureNative.projectResult after)) ⟨info, invalidState⟩

private theorem signature_result (storage : WrapperStorage) {text : Source} (valid : ValidText text)
    (frame : ParserState) (framed : ReaderFrame text frame) (info : PackageBindings.Metadata) :
    source.nativeSignature storage text frame info false = readSignature text frame info false :=
  (returnedValue_eq _ _ _ (source.signature_with_append storage.assertions storage.procedures storage.signatureBacking
    storage.signature valid frame framed info false)).trans (source.completion.signature.meaning valid frame framed info false)

noncomputable def specificationProcedures (storage : WrapperStorage) : ApplicationPackageProcedure.ProcedureCalls :=
  {storage.procedures with signature := source.nativeSignature storage}

private noncomputable def specificationCalls (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage) :
    SpecificationCalls :=
  SpecificationNative.rawCalls (source.completion.objects.specification reader storage.specification)
    (source.specificationProcedures storage)

private theorem specification_step (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    {text : Source} (valid : ValidText text) (state : SpecificationState) (framed : ReaderFrame text state.exports) :
    specificationStep (source.specificationCalls reader storage) text state =
      specificationStep (modelSpecificationCalls reader) text state := by
  let objects := source.completion.objects
  let branches := {objects.specificationBranches reader storage.specification with signature := source.nativeSignature storage}
  have dictionary : source.specificationCalls reader storage = objects.names.specification branches := rfl
  rw [dictionary]
  apply objects.names.specification_step branches reader valid state framed
  · exact source.signature_result storage valid state.exports framed state.info
  · exact interpreted_subtypeDeclaration _ objects.names.shared.inherited text valid state.exports false
      (objects.names.composed_state framed)
  · exact objects.specification_object_value reader storage.specification valid state.exports framed state.info

private theorem specification_loop (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    {text : Source} (valid : ValidText text) {state : SpecificationState} {exit : SpecificationExit}
    (run : SpecificationLoop (source.completion.objects.specification reader storage.specification) text state exit)
    (framed : ReaderFrame text state.exports) :
    SpecificationLoop (source.specificationCalls reader storage) text state exit := by
  have same (state : SpecificationState) (frame : ReaderFrame text state.exports) :=
    (source.specification_step reader storage valid state frame).trans
      (source.completion.objects.specification_step reader storage.specification valid state frame).symm
  induction run with
  | returned step => exact .returned ((same _ framed).trans step)
  | ready step => exact .ready ((same _ framed).trans step)
  | @next before _ _ step _ ih =>
    have baseStep := source.completion.objects.specification_step reader storage.specification valid before framed
    have after := specification_step_framed reader valid before framed
    rw [← baseStep, step] at after
    exact .next ((same _ framed).trans step) (ih after)

/-- The Signature procedure is called only inside the specification loop. -/
private theorem specification_exec_with_signature (base : SpecificationCalls)
    (signature : Source → ParserState → PackageBindings.Metadata → Bool → SignatureResult)
    {text : Source} {info : PackageBindings.Metadata} {result : ApplicationPackageDeclarations.SpecificationResult}
    (framed : SpecificationStartFramed text (specificationStart base text info))
    (loop : ∀ {state exit}, SpecificationLoop base text state exit → ReaderFrame text state.exports →
      SpecificationLoop {base with signature} text state exit)
    (original : SpecificationExec base text info result) :
    SpecificationExec {base with signature} text info result := by
  have start : specificationStart {base with signature} text info = specificationStart base text info := rfl
  have finish (state : SpecificationState) :
      finishSpecification {base with signature} text state = finishSpecification base text state := rfl
  unfold SpecificationExec at original ⊢
  rw [start]
  cases selected : specificationStart base text info with
  | returned _ => simpa only [selected] using original
  | loop state =>
    rw [selected] at framed
    rw [selected] at original
    obtain ⟨ending, run, observed⟩ := original
    refine ⟨ending, loop run framed, ?_⟩
    cases ending with
    | returned _ => exact observed
    | ready finalState => exact observed.trans (finish finalState).symm

private theorem specification_execution (reader : BooleanElaboration.Native.Reader)
    (storage : WrapperStorage) {text : Source} (valid : ValidText text)
    (info : PackageBindings.Metadata) :
    SpecificationExec (source.specificationCalls reader storage) text info (readSpecification reader text info) := by
  let objects := source.completion.objects
  let base := objects.specification reader storage.specification
  have start := objects.names.specification_start (objects.specificationBranches reader storage.specification)
    reader valid info
  change specificationStart base text info = specificationStart (modelSpecificationCalls reader) text info at start
  apply specification_exec_with_signature base (source.nativeSignature storage)
  · rw [start]
    exact specification_start_framed reader text info
  · exact fun run state => source.specification_loop reader storage valid run state
  · exact objects.specification_exec reader storage.specification valid info

noncomputable def nativeSpecification (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    (text : Source) (info : PackageBindings.Metadata) : ApplicationAdmission.SpecificationResult :=
  returnedValue (fun result => SpecificationNative.body.Exec
    (SpecificationNative.functions (source.completion.objects.specification reader storage.specification))
    (source.specificationProcedures storage) storage.specificationBacking
    (SpecificationNative.inputLocals storage.specification text info)
    (fun after => result = SpecificationNative.projectResult after)) ⟨info, invalidState⟩

theorem nativeSpecification_eq (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {text : Source} (valid : ValidText text)
    (info : PackageBindings.Metadata) :
    source.nativeSpecification reader storage text info = readSpecification reader text info := by
  apply returnedValue_eq
  intro result
  rw [SpecificationNative.exec_iff]
  have actual : SpecificationExec (source.specificationCalls reader storage) text info
      ((source.calls reader mainOther other).packageSpecification text info) :=
    source.specification_execution reader storage valid info
  constructor
  · exact fun run => run.unique actual
  · rintro rfl
    exact actual

def unitLocals (storage : WrapperStorage) (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) :
    ApplicationNative.Locals :=
  ((storage.unit.set .source "text" text).set .state "exports" exports).set .metadata "info" info

noncomputable def nativeUnit (reader : BooleanElaboration.Native.Reader) (storage : WrapperStorage)
    (text : Source) (exports : ParserState) (info : PackageBindings.Metadata) : BodyResult :=
  ((ApplicationPackageUnit.Native.body.eval
    (ApplicationPackageUnit.Native.modelFunctions (source.completion.unitCalls reader))
    (ApplicationPackageUnit.Native.modelProcedures (source.completion.unitCalls reader))
    (text.length + 2) (unitLocals storage text exports info)).map ApplicationPackageUnit.Native.observed).getD ⟨info, false⟩

theorem nativeUnit_eq (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage)
    {text : Source} (valid : ValidText text) (exports : ParserState) (framed : ReaderFrame text exports)
    (info : PackageBindings.Metadata) (typed : info.Typed) (cursor : ValidCursor text (info.units .packageBody).first) :
    source.nativeUnit reader storage text exports info = (source.calls reader mainOther other).packageBody text exports info := by
  let locals := unitLocals storage text exports info
  have actual := source.unit_call reader mainOther other locals valid framed typed cursor
  change (ApplicationPackageUnit.Native.body.eval _ _ (text.length + 2) locals).map ApplicationPackageUnit.Native.observed =
    some ((source.calls reader mainOther other).packageBody text exports info) at actual
  unfold nativeUnit
  rw [actual] <;> rfl

def nativeMain (mainOther : ApplicationPackageMain.Calls) (storage : WrapperStorage)
    (sources : Bundle) (exports : ParserState) (info : PackageBindings.Metadata) : AnalysisResult :=
  ApplicationPackageMain.Native.mainBody.eval (ApplicationPackageMain.Native.modelFunctions (source.main.calls mainOther))
    (((storage.main.set .bundle "sources" sources).set .state "exports" exports).set .metadata "info" info)

def nativeState (storage : WrapperStorage) (text : Source) (frame : ParserState) : Bool :=
  ApplicationPackageFrames.ValidityNative.validStateBody.eval
    (ApplicationPackageFrames.ValidityNative.importedCalls source.completion.objects.names.validity)
    ((storage.state.set .source "text" text).set .state "state" frame)

theorem nativeState_eq (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {text : Source} (valid : ValidText text)
    (frame : ParserState) (typed : ApplicationPackageFrames.ValidityNative.ImportedTypes frame) :
    source.nativeState storage text frame = (source.calls reader mainOther other).stateValid text frame :=
  source.state_guard reader mainOther other ((storage.state.set .source "text" text).set .state "state" frame) valid typed

theorem nativeMain_eq (reader : BooleanElaboration.Native.Reader) (mainOther : ApplicationPackageMain.Calls)
    (other : ApplicationAdmission.Calls) (storage : WrapperStorage) {sources : Bundle} (valid : sources.Valid)
    (exports : ParserState) (framed : ReaderFrame (ApplicationPackageMain.textOf sources) exports)
    (info : PackageBindings.Metadata) (typed : info.Typed)
    (complete : PackageBindings.completeMetadata (ApplicationPackageNames.metadataText (ApplicationPackageMain.textOf sources)) info = true) :
    source.nativeMain mainOther storage sources exports info = (source.model reader mainOther other).packageMain sources exports info :=
  source.main_call reader mainOther other
    (((storage.main.set .bundle "sources" sources).set .state "exports" exports).set .metadata "info" info)
    valid framed typed complete

/-- Normalized's constrained local String slides any source slice to index one.
The primitive interpretation supplies the byte contents independently of its input lower bound. -/
def normalizedValue (value : ApplicationUnits.Native.SourceValue) : ApplicationUnits.Native.SourceValue :=
  ⟨1, source.output.normalize value.bytes⟩

theorem nativePrefix (sources : Bundle) (valid : sources.Valid) (kind : UnitKind) :
    source.units.unitPrefix sources kind = ⟨1, sources.prefix kind⟩ ∧
    (source.units.unitPrefix sources kind).bytes.length = (sources.units kind).after - 1 ∧
    ValidText (sources.prefix kind) := by
  have prefixValue := (source.unit_slices sources valid kind).2
  exact ⟨prefixValue, by rw [prefixValue]; exact sources.prefix_length valid kind,
    specification_prefix_valid sources valid kind⟩

theorem normalizedUnit (sources : Bundle) (valid : sources.Valid) (kind : UnitKind) :
    source.units.unitSource sources kind = ⟨(sources.units kind).first, sources.unitSource kind⟩ ∧
    source.normalizedValue (source.units.unitSource sources kind) = ⟨1, sources.unitSource kind⟩ ∧
    ValidText (sources.unitSource kind) := by
  have slice := (source.unit_slices sources valid kind).1
  have extent := sources.unitSource_length valid kind
  have span := sources.span_bounds valid kind
  have capacity := valid.1.2.1
  have domain : ValidText (sources.unitSource kind) := by
    unfold ValidText
    constructor <;> omega
  refine ⟨slice, ?_, domain⟩
  rw [slice]
  exact congrArg (ApplicationUnits.Native.SourceValue.mk 1) (source.normalization _ domain.2)

end InterpretedSource
end Silver.ApplicationPackageSourceBridge
