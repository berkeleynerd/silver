module

public import Silver.ScalarInitializerPackedNativeCalls
public import Silver.ProtectedCurrentProgram

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentOuter
open Compose ApplicationAdmission ApplicationUnits
open ApplicationPackageSourceBridge (WrapperStorage)

/-- The original outer wrapper retains its native source, budget, validity
and metadata workers. The three package callbacks are supplied together. -/
def functions (outer : OuterReaders) (units : ApplicationUnits.Native.Calls)
    (storage : WrapperStorage) (calls : Calls) : ApplicationNative.Calls Native.Fn
  | _, .sourcesValid => units.valid
  | _, .allowedSource => fun text => Silver.Expressions.allowedBody.evalWith
      (Output.Expressions.memberCalls outer.outputCalls outer.output) {text}
  | _, .normalized => outer.output.normalize
  | _, .unitSource => fun sources kind => (units.unitSource sources kind).bytes
  | _, .prefix => fun sources kind => (units.unitPrefix sources kind).bytes
  | _, .stateValid => PackedNative.validState storage
  | _, .noName => {}
  | _, .hasMainDeclaration => fun text => PackageBindings.Native.modelCalls.hasMainDeclaration
      (ApplicationPackageNames.metadataText text)
  | _, .completeMetadata => fun text => PackageBindings.Native.modelCalls.completeMetadata
      (ApplicationPackageNames.metadataText text)
  | _, .functionsValid => FunctionBindings.Native.modelCalls.validMetadata
  | _, .entryFree => ApplicationPackageNames.entryFree
  | _, .proceduresValid => ProcedureBindings.Native.modelCalls.validMetadata
  | _, .packageMain => calls.packageMain
  | _, .analyzeApplication | _, .analyzeModel | _, .analyze => fun _ => invalidAnalysis

def callees (outer : OuterReaders) (units : ApplicationUnits.Native.Calls)
    (storage : WrapperStorage) (calls : Calls) : Native.Callees where
  function := functions outer units storage calls
  chargeUnit := PackedNative.charge outer storage
  packageSpecification := calls.packageSpecification
  packageBody := calls.packageBody

private theorem after_charges (outer : OuterReaders) (units : ApplicationUnits.Native.Calls)
    (source : ApplicationUnits.InterpretedSource units) (storage : WrapperStorage)
    (calls : Calls) (state : calls.stateValid = ApplicationPackageFrames.stateValid)
    (sources : Bundle) (valid : sources.Valid) :
    Native.afterCharges (callees outer units storage calls) sources =
      Native.afterCharges (Native.modelCallees calls) sources := by
  let actual := callees outer units storage calls
  let modeled := Native.modelCallees calls
  have prefixValue (kind : UnitKind) :
      actual.function _ .prefix sources kind = modeled.function _ .prefix sources kind :=
    congrArg ApplicationUnits.Native.SourceValue.bytes (ApplicationUnits.interpreted_prefix units source sources valid kind)
  have specification (text info) : actual.packageSpecification text info = modeled.packageSpecification text info := rfl
  have body (text exports info) : actual.packageBody text exports info = modeled.packageBody text exports info := rfl
  have framed (text exports) : actual.function _ .stateValid text exports = modeled.function _ .stateValid text exports := by
    change PackedNative.validState storage text exports = calls.stateValid text exports
    rw [state]
    exact ApplicationPackageFrames.ValidityNative.validState_meaning _
  have main (exports info) : actual.function _ .packageMain sources exports info = modeled.function _ .packageMain sources exports info := rfl
  have metadata (text info) : actual.function _ .completeMetadata text info = modeled.function _ .completeMetadata text info := rfl
  have finish (result) : Native.checkedResult actual sources result = Native.checkedResult modeled sources result := rfl
  change Native.afterCharges actual sources = Native.afterCharges modeled sources
  simp only [Native.afterCharges, Native.afterSpecification, Native.afterUnit,
    prefixValue, specification, body, framed, main, metadata, finish]

private theorem charge_units (outer : OuterReaders) (units : ApplicationUnits.Native.Calls)
    (source : ApplicationUnits.InterpretedSource units) (storage : WrapperStorage)
    (calls : Calls) (state : calls.stateValid = ApplicationPackageFrames.stateValid)
    (budget : calls.chargeUnit = chargeUnit) (sources : Bundle) (valid : sources.Valid)
    (kinds : List UnitKind) (remaining : Nat) :
    let actual := callees outer units storage calls
    let modeled := Native.modelCallees calls
    Native.chargeThen actual sources (fun _ => Native.afterCharges actual sources) kinds remaining =
      Native.chargeThen modeled sources (fun _ => Native.afterCharges modeled sources) kinds remaining := by
  let actual := callees outer units storage calls
  let modeled := Native.modelCallees calls
  induction kinds generalizing remaining with
  | nil => exact after_charges outer units source storage calls state sources valid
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
    have charged : actual.chargeUnit text remaining = modeled.chargeUnit text remaining := by
      change PackedNative.charge outer storage text remaining = calls.chargeUnit text remaining
      rw [budget]
      exact PackedNative.charge_eq outer storage text domain remaining
    change (if !(actual.chargeUnit (actual.function _ .normalized (actual.function _ .unitSource sources kind)) remaining).accepted
      then invalidAnalysis else _) = (if !(modeled.chargeUnit text remaining).accepted then invalidAnalysis else _)
    rw [slice, charged]
    split
    · rfl
    · exact ih _

/-- Replace only the outer native workers by their proved models. This
complete-result comparison covers every representable input and all rejected
paths, before any package or Main acceptance is known. -/
theorem analyze (outer : OuterReaders) (units : ApplicationUnits.Native.Calls)
    (source : ApplicationUnits.InterpretedSource units) (storage : WrapperStorage)
    (calls : Calls) (state : calls.stateValid = ApplicationPackageFrames.stateValid)
    (budget : calls.chargeUnit = chargeUnit) (alphabet : calls.allowedSource = outer.output.allowed)
    (locals : ApplicationNative.Locals) (represented : (locals .bundle "sources").Representable) :
    Native.analyzeBody.eval (callees outer units storage calls) locals =
      Native.analyzeBody.eval (Native.modelCallees calls) locals := by
  let sources := locals .bundle "sources"
  let actual := callees outer units storage calls
  let modeled := Native.modelCallees calls
  rw [Native.analyzeBody_control, Native.analyzeBody_control]
  change Native.wrapperControl actual sources = Native.wrapperControl modeled sources
  have layout : actual.function _ .sourcesValid sources = decide sources.Layout := by
    change units.valid sources = decide sources.Layout
    rw [source.valid sources represented, ApplicationUnits.validBody_meaning]
  have allowed : actual.function _ .allowedSource (sources.pool.take sources.used) =
      modeled.function _ .allowedSource (sources.pool.take sources.used) := by
    change Silver.Expressions.allowedBody.evalWith
      (Output.Expressions.memberCalls outer.outputCalls outer.output) {text := sources.pool.take sources.used} =
        calls.allowedSource (sources.pool.take sources.used)
    rw [alphabet]
    exact (outer.outputSource.allowed _).symm
  unfold Native.wrapperControl
  rw [layout, allowed]
  change (if !(decide sources.Layout) || !(modeled.function _ .allowedSource (sources.pool.take sources.used))
    then invalidAnalysis else _) = (if !(decide sources.Layout) || !(modeled.function _ .allowedSource (sources.pool.take sources.used))
    then invalidAnalysis else _)
  split
  · rfl
  · rename_i passed
    have guards := Bool.eq_false_iff.mpr passed
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at guards
    exact charge_units outer units source storage calls state budget sources ⟨represented, guards.1⟩ _ _

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentOuter
