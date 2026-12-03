module

public import Silver.ApplicationAdmissionPackageComposition

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackedOuter
open Compose ApplicationUnits ApplicationAdmission

abbrev UnitReader := Source → ParserState → PackageBindings.Metadata → BodyResult
abbrev MainReader := Bundle → ParserState → PackageBindings.Metadata → AnalysisResult

/-- Change the specification callback at the point where Analyze_Application
invokes it on a validated bundle. Its two output records are consumed whole. -/
theorem replace_specification (base : Native.Callees) (spec : Source → PackageBindings.Metadata → SpecificationResult)
    (locals : ApplicationNative.Locals)
    (same : let sources := locals .bundle "sources"
      base.function _ .sourcesValid sources = true →
      spec (base.function _ .prefix sources .packageSpecification) {units := sources.units} =
        base.packageSpecification (base.function _ .prefix sources .packageSpecification) {units := sources.units}) :
    Native.analyzeBody.eval {base with packageSpecification := spec} locals = Native.analyzeBody.eval base locals := by
  let sources := locals .bundle "sources"
  let actual := {base with packageSpecification := spec}
  rw [Native.analyzeBody_control, Native.analyzeBody_control]
  change Native.wrapperControl actual sources = Native.wrapperControl base sources
  unfold Native.wrapperControl
  split
  · rfl
  · rename_i continuing
    have guards := Bool.eq_false_iff.mpr continuing
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at guards
    have valid : base.function _ .sourcesValid sources = true := guards.1
    have after : Native.afterCharges actual sources = Native.afterCharges base sources :=
      congrArg (Native.afterSpecification base sources) (same valid)
    have charges (kinds : List UnitKind) (remaining : Nat) :
        Native.chargeThen actual sources (fun _ => Native.afterCharges actual sources) kinds remaining =
          Native.chargeThen base sources (fun _ => Native.afterCharges base sources) kinds remaining := by
      induction kinds generalizing remaining with
      | nil => exact after
      | cons kind rest ih =>
        change (if !(base.chargeUnit _ remaining).accepted then invalidAnalysis else _) =
          (if !(base.chargeUnit _ remaining).accepted then invalidAnalysis else _)
        split
        · rfl
        · exact ih _
    exact charges _ _

/-- Replace just the two executable package callbacks. Source layout, charging,
specification reading and all post-return validity checks keep their original
callee interpretations. -/
def withReaders (base : Native.Callees) (unit : UnitReader) (main : MainReader) : Native.Callees where
  function := fun ty name => match name with
    | .packageMain => main
    | name => base.function ty name
  chargeUnit := base.chargeUnit
  packageSpecification := base.packageSpecification
  packageBody := unit

theorem checked_result (base : Native.Callees) (unit : UnitReader) (main : MainReader)
    (sources : Bundle) (value : AnalysisResult) :
    Native.checkedResult (withReaders base unit main) sources value =
      Native.checkedResult base sources value := rfl

/-- Compare Main only after the original Unit acceptance, metadata and export
guards. Its whole returned record is compared before the final wrapper guards. -/
theorem after_unit (base : Native.Callees) (unit : UnitReader) (main : MainReader)
    (sources : Bundle) (exports : ParserState) (body : BodyResult)
    (same : body.accepted = true →
      base.function _ .completeMetadata (sources.pool.take sources.used) body.info = true →
      base.function _ .stateValid (sources.pool.take sources.used) exports = true →
      main sources exports body.info = base.function _ .packageMain sources exports body.info) :
    Native.afterUnit (withReaders base unit main) sources exports body =
      Native.afterUnit base sources exports body := by
  change (if !body.accepted || !(base.function _ .completeMetadata (sources.pool.take sources.used) body.info) ||
      !(base.function _ .stateValid (sources.pool.take sources.used) exports) then invalidAnalysis
    else Native.checkedResult (withReaders base unit main) sources (main sources exports body.info)) = _
  unfold Native.afterUnit
  dsimp only
  split
  · rfl
  · rename_i continued
    have guards := Bool.eq_false_iff.mpr continued
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at guards
    rw [same guards.1.1 guards.1.2 guards.2]
    exact checked_result base unit main sources _

/-- The package-unit callback is compared on the actual specification result,
including a rejected Unit result. Neither callback law assumes Main accepts. -/
theorem after_specification (base : Native.Callees) (unit : UnitReader) (main : MainReader)
    (sources : Bundle) (specification : SpecificationResult)
    (sameUnit : specification.exports.position ≠ 0 →
      base.function _ .stateValid (base.function _ .prefix sources .packageBody) specification.exports = true →
      unit (base.function _ .prefix sources .packageBody) specification.exports specification.info =
        base.packageBody (base.function _ .prefix sources .packageBody) specification.exports specification.info)
    (sameMain : specification.exports.position ≠ 0 →
      base.function _ .stateValid (base.function _ .prefix sources .packageBody) specification.exports = true →
      let body := base.packageBody (base.function _ .prefix sources .packageBody) specification.exports specification.info
      body.accepted = true →
      base.function _ .completeMetadata (sources.pool.take sources.used) body.info = true →
      base.function _ .stateValid (sources.pool.take sources.used) specification.exports = true →
      main sources specification.exports body.info =
        base.function _ .packageMain sources specification.exports body.info) :
    Native.afterSpecification (withReaders base unit main) sources specification =
      Native.afterSpecification base sources specification := by
  change (if decide (specification.exports.position = 0) ||
      !(base.function _ .stateValid (base.function _ .prefix sources .packageBody) specification.exports)
    then invalidAnalysis
    else Native.afterUnit (withReaders base unit main) sources specification.exports
      (unit (base.function _ .prefix sources .packageBody) specification.exports specification.info)) = _
  unfold Native.afterSpecification
  dsimp only
  split
  · rfl
  · rename_i continued
    have guards := Bool.eq_false_iff.mpr continued
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at guards
    rw [sameUnit guards.1 guards.2]
    exact after_unit base unit main sources specification.exports _ (sameMain guards.1 guards.2)

private theorem charges (base : Native.Callees) (unit : UnitReader) (main : MainReader)
    (sources : Bundle)
    (after : Native.afterCharges (withReaders base unit main) sources = Native.afterCharges base sources)
    (kinds : List UnitKind) (remaining : Nat) :
    Native.chargeThen (withReaders base unit main) sources
        (fun _ => Native.afterCharges (withReaders base unit main) sources) kinds remaining =
      Native.chargeThen base sources (fun _ => Native.afterCharges base sources) kinds remaining := by
  induction kinds generalizing remaining with
  | nil => exact after
  | cons kind rest ih =>
    change (if !(base.chargeUnit (base.function _ .normalized (base.function _ .unitSource sources kind)) remaining).accepted
      then invalidAnalysis else _) = (if !(base.chargeUnit
        (base.function _ .normalized (base.function _ .unitSource sources kind)) remaining).accepted
      then invalidAnalysis else _)
    split
    · rfl
    · exact ih _

/-- Propagate the two reached callback equalities through the actual typed
Analyze_Application body. The source, specification, Unit and Main rejection
paths are all retained, and arbitrary incoming wrapper locals stay arbitrary.
Concrete callers must derive both laws from their worker library and reached
prefix; these laws are not additional application-admission conditions. -/
theorem analyze (base : Native.Callees) (unit : UnitReader) (main : MainReader)
    (locals : ApplicationNative.Locals)
    (sameUnit :
      let sources := locals .bundle "sources"
      base.function _ .sourcesValid sources = true →
      base.function _ .allowedSource (sources.pool.take sources.used) = true →
      let specification := base.packageSpecification
        (base.function _ .prefix sources .packageSpecification) {units := sources.units}
      specification.exports.position ≠ 0 →
      base.function _ .stateValid (base.function _ .prefix sources .packageBody) specification.exports = true →
      unit (base.function _ .prefix sources .packageBody) specification.exports specification.info =
        base.packageBody (base.function _ .prefix sources .packageBody) specification.exports specification.info)
    (sameMain :
      let sources := locals .bundle "sources"
      base.function _ .sourcesValid sources = true →
      base.function _ .allowedSource (sources.pool.take sources.used) = true →
      let specification := base.packageSpecification
        (base.function _ .prefix sources .packageSpecification) {units := sources.units}
      specification.exports.position ≠ 0 →
      base.function _ .stateValid (base.function _ .prefix sources .packageBody) specification.exports = true →
      let body := base.packageBody (base.function _ .prefix sources .packageBody) specification.exports specification.info
      body.accepted = true →
      base.function _ .completeMetadata (sources.pool.take sources.used) body.info = true →
      base.function _ .stateValid (sources.pool.take sources.used) specification.exports = true →
      main sources specification.exports body.info =
        base.function _ .packageMain sources specification.exports body.info) :
    Native.analyzeBody.eval (withReaders base unit main) locals = Native.analyzeBody.eval base locals := by
  rw [Native.analyzeBody_control, Native.analyzeBody_control]
  let sources := locals .bundle "sources"
  change (if !(base.function _ .sourcesValid sources) ||
      !(base.function _ .allowedSource (sources.pool.take sources.used)) then invalidAnalysis
    else Native.chargeThen (withReaders base unit main) sources
      (fun _ => Native.afterCharges (withReaders base unit main) sources) originalKinds maxConcatenations) = _
  unfold Native.wrapperControl
  split
  · rfl
  · rename_i continued
    have guards := Bool.eq_false_iff.mpr continued
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at guards
    apply charges
    exact after_specification base unit main sources _ (sameUnit guards.1 guards.2) (sameMain guards.1 guards.2)

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackedOuter
