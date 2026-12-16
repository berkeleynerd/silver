module

public import Silver.ApplicationPackageUnitMetadata
public import Silver.ApplicationPackageSpecificationMetadataImports
public import Silver.ApplicationPackageMainBodyComposition
public import Silver.ApplicationAdmissionEquations
public import Silver.ProtectedApplicationAdmissionHistory
public import Silver.ProtectedPackageReaderTypes

@[expose] public section

namespace Silver.ApplicationAdmission
open Compose Compose.Expressions ApplicationUnits ApplicationPackageDeclarations
open ApplicationPackageBodies

namespace Native

/-- The final guard reads the function and procedure tables only after Main
has accepted. Keep the guard in the order of the source expression. -/
def checkedResult (callees : Callees) (sources : Bundle) (value : AnalysisResult) : AnalysisResult :=
  let text := sources.pool.take sources.used
  if !value.accepted || !unitsEqual value.packageInfo.units sources.units ||
      (decide (value.packageInfo.protectedObject ≠ callees.function _ .noName) &&
        !(callees.function _ .hasMainDeclaration text value.packageInfo)) ||
      !(callees.function _ .completeMetadata text value.packageInfo) ||
      !(callees.function _ .functionsValid text value.mainFunctions) ||
      !(callees.function _ .proceduresValid text value.mainProcedures) ||
      !(callees.function _ .entryFree text value.packageInfo) then invalidAnalysis
  else value

/-- The final application guard either preserves the complete Main result,
including both operation sets and the independent I/O context flag, or
returns the default invalid record. -/
theorem checkedResult_disposition (callees : Callees) (sources : Bundle) (value : AnalysisResult) :
    let result := checkedResult callees sources value
    (result.accepted = true → result = value) ∧
      (result.accepted = false → result = invalidAnalysis) := by
  dsimp only
  unfold checkedResult
  dsimp only
  split
  · simp [invalidAnalysis]
  · rename_i passed
    have accepted : value.accepted = true := by
      cases flag : value.accepted <;> simp_all
    simp [accepted]

def afterUnit (callees : Callees) (sources : Bundle) (exports : ParserState) (body : BodyResult) :
    AnalysisResult :=
  let text := sources.pool.take sources.used
  if !body.accepted || !(callees.function _ .completeMetadata text body.info) ||
      !(callees.function _ .stateValid text exports) then invalidAnalysis
  else checkedResult callees sources (callees.function _ .packageMain sources exports body.info)

def afterSpecification (callees : Callees) (sources : Bundle) (specification : SpecificationResult) :
    AnalysisResult :=
  let text := callees.function _ .prefix sources .packageBody
  if decide (specification.exports.position = 0) || !(callees.function _ .stateValid text specification.exports)
  then invalidAnalysis
  else afterUnit callees sources specification.exports (callees.packageBody text specification.exports specification.info)

def afterCharges (callees : Callees) (sources : Bundle) : AnalysisResult :=
  afterSpecification callees sources (callees.packageSpecification
    (callees.function _ .prefix sources .packageSpecification) {units := sources.units})

def chargeThen (callees : Callees) (sources : Bundle) (next : Nat → AnalysisResult) :
    List UnitKind → Nat → AnalysisResult
  | [], remaining => next remaining
  | kind :: rest, remaining =>
      let text := callees.function _ .normalized (callees.function _ .unitSource sources kind)
      let charged := callees.chargeUnit text remaining
      if !charged.accepted then invalidAnalysis else chargeThen callees sources next rest charged.remaining

def wrapperControl (callees : Callees) (sources : Bundle) : AnalysisResult :=
  if !(callees.function _ .sourcesValid sources) ||
      !(callees.function _ .allowedSource (sources.pool.take sources.used)) then invalidAnalysis
  else chargeThen callees sources (fun _ => afterCharges callees sources) originalKinds maxConcatenations

/- Each suffix ends at a source command boundary. The tree equation below
   checks their exact grouping before any local frame is evaluated. -/
private def resultCommands : Command := .list [
  .choose resultRejected (.returned .invalidAnalysis) .nothing,
  .returned result]

private def afterUnitCommands : Command :=
  .sequence (.choose bodyRejected (.returned .invalidAnalysis) .nothing)
    (.sequence (.assign (.variable "result") (.app (.app (.app (.function .packageMain) sourceBundle) exports) info))
      resultCommands)

private def afterSpecificationCommands : Command :=
  .sequence (.choose specificationRejected (.returned .invalidAnalysis) .nothing)
    (.sequence (.packageBody (unitPrefix .packageBody) exports (.variable "info") (.variable "accepted"))
      afterUnitCommands)

private def afterChargeCommands : Command :=
  .sequence (.assign (.field .infoUnits (.variable "info")) (.field .bundleUnits sourceBundle))
    (.sequence (.packageSpecification (unitPrefix .packageSpecification) (.variable "info") (.variable "exports"))
      afterSpecificationCommands)

private def chargeCommands : Command := .list [
  .chargeUnit (.app (.function .normalized)
    (.app (.app (.function .unitSource) sourceBundle) (.variable "unit")))
    (.variable "remaining") (.variable "accepted"),
  .choose (.not (.variable "accepted")) (.returned .invalidAnalysis) .nothing]

private theorem analyze_commands : analyzeBody.commands =
    .sequence (.choose sourceRejected (.returned .invalidAnalysis) .nothing)
      (.sequence (.forUnits "unit" chargeCommands) afterChargeCommands) := rfl

private theorem result_control (callees : Callees) (locals : ApplicationNative.Locals)
    (next : ApplicationNative.Locals → AnalysisResult) :
    resultCommands.eval callees locals next =
      checkedResult callees (locals .bundle "sources") (locals .analysis "result") := by
  dsimp only [resultCommands, Command.list, List.foldr, Command.eval, resultRejected,
    sourceBundle, sourceText, result, ApplicationNative.Expr.eval, ApplicationNative.Field.get, checkedResult] <;> rfl

private theorem unit_control (callees : Callees) (locals : ApplicationNative.Locals)
    (next : ApplicationNative.Locals → AnalysisResult) :
    afterUnitCommands.eval callees locals next =
      afterUnit callees (locals .bundle "sources") (locals .state "exports")
        ⟨locals .metadata "info", locals .truth "accepted"⟩ := by
  let value := callees.function _ .packageMain (locals .bundle "sources") (locals .state "exports")
    (locals .metadata "info")
  change (if bodyRejected.eval callees.function locals then invalidAnalysis
    else resultCommands.eval callees (locals.set .analysis "result" value) next) = _
  exact congrArg (fun continued => if bodyRejected.eval callees.function locals then invalidAnalysis else continued)
    (result_control callees (locals.set .analysis "result" value) next)

private theorem specification_control (callees : Callees) (locals : ApplicationNative.Locals)
    (next : ApplicationNative.Locals → AnalysisResult) :
    afterSpecificationCommands.eval callees locals next =
      afterSpecification callees (locals .bundle "sources") ⟨locals .metadata "info", locals .state "exports"⟩ := by
  let text := callees.function _ .prefix (locals .bundle "sources") .packageBody
  let body := callees.packageBody text (locals .state "exports") (locals .metadata "info")
  change (if specificationRejected.eval callees.function locals then invalidAnalysis else
    afterUnitCommands.eval callees ((locals.set .metadata "info" body.info).set .truth "accepted" body.accepted) next) = _
  exact congrArg (fun continued => if specificationRejected.eval callees.function locals then invalidAnalysis else continued)
    (unit_control callees ((locals.set .metadata "info" body.info).set .truth "accepted" body.accepted) next)

private def startSpecification (callees : Callees) (sources : Bundle) (incoming : PackageBindings.Metadata) :
    AnalysisResult :=
  afterSpecification callees sources (callees.packageSpecification
    (callees.function _ .prefix sources .packageSpecification) {incoming with units := sources.units})

private theorem charges_done (callees : Callees) (locals : ApplicationNative.Locals)
    (next : ApplicationNative.Locals → AnalysisResult) :
    afterChargeCommands.eval callees locals next =
      startSpecification callees (locals .bundle "sources") (locals .metadata "info") := by
  let sources := locals .bundle "sources"
  let seed := {locals .metadata "info" with units := sources.units}
  let read := callees.packageSpecification (callees.function _ .prefix sources .packageSpecification) seed
  let seeded := locals.set .metadata "info" seed
  change afterSpecificationCommands.eval callees
    ((seeded.set .metadata "info" read.info).set .state "exports" read.exports) next = _
  simp only [specification_control, startSpecification, seeded, ApplicationNative.Locals.set, read, seed, sources,
    reduceCtorEq, ↓reduceIte, ↓reduceDIte] <;> rfl

private theorem charge_iteration (callees : Callees) (locals : ApplicationNative.Locals) (kind : UnitKind)
    (next : ApplicationNative.Locals → AnalysisResult) :
    (chargeCommands.eval callees (locals.set .unitKind "unit" kind) next) =
      let text := callees.function _ .normalized (callees.function _ .unitSource (locals .bundle "sources") kind)
      let charged := callees.chargeUnit text (locals .number "remaining")
      if !charged.accepted then invalidAnalysis else
        next (((locals.set .unitKind "unit" kind).set .number "remaining" charged.remaining).set
          .truth "accepted" charged.accepted) := by
  dsimp only [chargeCommands, Command.list, List.foldr, Command.eval, Location.set, Location.expression,
    ApplicationNative.Expr.eval, sourceBundle] <;>
    simp only [ApplicationNative.Locals.set, reduceCtorEq, ↓reduceIte, ↓reduceDIte] <;> rfl

/- Charge writes the budget and acceptance flag. On loop exit the remaining
   source commands read the Bundle and incoming metadata from the frame. -/
private theorem charge_loop (callees : Callees) (finish : Bundle → PackageBindings.Metadata → AnalysisResult)
    (kinds : List UnitKind) (locals : ApplicationNative.Locals) :
    forKinds (fun frame k => chargeCommands.eval callees frame k) "unit" kinds locals
      (fun frame => finish (frame .bundle "sources") (frame .metadata "info")) =
      chargeThen callees (locals .bundle "sources")
        (fun _ => finish (locals .bundle "sources") (locals .metadata "info")) kinds (locals .number "remaining") := by
  induction kinds generalizing locals with
  | nil => rfl
  | cons kind rest ih =>
    let text := callees.function _ .normalized (callees.function _ .unitSource (locals .bundle "sources") kind)
    let charged := callees.chargeUnit text (locals .number "remaining")
    let updated := ((locals.set .unitKind "unit" kind).set .number "remaining" charged.remaining).set
      .truth "accepted" charged.accepted
    change chargeCommands.eval callees (locals.set .unitKind "unit" kind)
      (fun frame => forKinds (fun current k => chargeCommands.eval callees current k) "unit" rest frame
        (fun ready => finish (ready .bundle "sources") (ready .metadata "info"))) = _
    refine (charge_iteration callees locals kind _).trans ?_
    exact congrArg (fun continued => if !charged.accepted then invalidAnalysis else continued) (ih updated)

/-- Expand the certified command tree with all callee slots still arbitrary.
The procedure arguments, output destinations and enumeration order are
determined by the evaluator, for any values of the uninitialized locals. -/
theorem analyzeBody_control (callees : Callees) (locals : ApplicationNative.Locals) :
    analyzeBody.eval callees locals = wrapperControl callees (locals .bundle "sources") := by
  let initial := (locals.set .metadata "info" {}).set .number "remaining" maxConcatenations
  let fallthrough := fun _ : ApplicationNative.Locals => invalidAnalysis
  change analyzeBody.commands.eval callees initial fallthrough = _
  refine (congrArg (fun commands : Command => commands.eval callees initial fallthrough) analyze_commands).trans ?_
  change (if sourceRejected.eval callees.function initial then invalidAnalysis else
    forKinds (fun frame k => chargeCommands.eval callees frame k) "unit" originalKinds initial
      (fun frame => afterChargeCommands.eval callees (frame.set .unitKind "unit" (initial .unitKind "unit")) fallthrough)) = _
  have restored (frame : ApplicationNative.Locals) :
      afterChargeCommands.eval callees (frame.set .unitKind "unit" (initial .unitKind "unit")) fallthrough =
        startSpecification callees (frame .bundle "sources") (frame .metadata "info") :=
    charges_done callees _ fallthrough
  have loopEq := congrArg
    (forKinds (fun frame k => chargeCommands.eval callees frame k) "unit" originalKinds initial)
    (funext restored)
  exact congrArg (fun continued => if sourceRejected.eval callees.function initial then invalidAnalysis else continued)
    (loopEq.trans (charge_loop callees (startSpecification callees) originalKinds initial))

end Native

/-- Preserve the ordinary-package model's source/budget interfaces while
composing its Specification, Unit and Main readers. The source and budget imports are connected
separately; this definition is not an application safety certificate. -/
noncomputable def packageCalls (library : ApplicationPackageCompletion.Library)
    (reader : BooleanElaboration.Native.Reader) (main : ApplicationPackageMain.Calls)
    (other : Calls) : Calls :=
  {other with
    stateValid := ApplicationPackageFrames.stateValid
    packageSpecification := readSpecification reader
    packageBody := readBody reader (ApplicationPackageCompletion.LeafLibraries.model (library.calls reader))
    packageMain := ApplicationPackageMain.packageMainAt main}

/-- Only Main differs between these wrappers. Its agreement is required at the
actual reached call, after both original guards; rejected paths require nothing
about an uncalled parser. -/
private theorem analyze_main_congr (calls : Calls)
    (left right : Bundle → ParserState → PackageBindings.Metadata → AnalysisResult)
    (sources : Bundle)
    (same : sources.Layout →
      let specification := calls.packageSpecification (sources.prefix .packageSpecification) {units := sources.units}
      let body := calls.packageBody (sources.prefix .packageBody) specification.exports specification.info
      calls.stateValid (sources.prefix .packageBody) specification.exports = true →
      body.accepted = true →
      PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ body.info = true →
      calls.stateValid (sources.pool.take sources.used) specification.exports = true →
      left sources specification.exports body.info = right sources specification.exports body.info) :
    analyzeApplication {calls with packageMain := left} sources =
      analyzeApplication {calls with packageMain := right} sources := by
  have budgets (main : Bundle → ParserState → PackageBindings.Metadata → AnalysisResult) :
      chargeUnits {calls with packageMain := main} sources originalKinds maxConcatenations =
        chargeUnits calls sources originalKinds maxConcatenations := rfl
  simp only [analyzeApplication, budgets]
  split
  · rfl
  · rename_i entered
    have layout : sources.Layout := by
      have passed := Bool.eq_false_iff.mpr entered
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at passed
      exact passed.1
    cases charged : chargeUnits calls sources originalKinds maxConcatenations with
    | none => rfl
    | some remaining =>
      dsimp only
      split
      · rfl
      · rename_i specificationPassed
        have specificationGuard := Bool.eq_false_iff.mpr specificationPassed
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at specificationGuard
        split
        · rfl
        · rename_i bodyPassed
          have bodyGuard := Bool.eq_false_iff.mpr bodyPassed
          simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at bodyGuard
          rw [same layout specificationGuard.2 bodyGuard.1.1 bodyGuard.1.2 bodyGuard.2]

/-- The wrapper's Specification output and successful Unit result supply the
native Main component types. Its executable state and completion guards supply
the other Main preconditions; none is assumed as a successful semantic check. -/
theorem package_main_imports (library : ApplicationPackageCompletion.Library)
    (reader : BooleanElaboration.Native.Reader) (main : ApplicationPackageMain.BodyLibraries)
    (mainOther : ApplicationPackageMain.Calls) (other : Calls) (sources : Bundle)
    (represented : sources.Representable) :
    analyzeApplication (packageCalls library reader (main.calls mainOther) other) sources =
      analyzeApplication (packageCalls library reader (main.model mainOther) other) sources := by
  apply analyze_main_congr (packageCalls library reader mainOther other)
    (ApplicationPackageMain.packageMainAt (main.calls mainOther))
    (ApplicationPackageMain.packageMainAt (main.model mainOther)) sources
  intro layout
  dsimp only
  intro specificationValid accepted complete mainValid
  have valid : sources.Valid := ⟨represented, layout⟩
  have specified := readSpecification_typed reader
    (specification_prefix_valid sources valid .packageSpecification)
    {units := sources.units} (specification_seed_typed sources represented)
  have framed : ReaderFrame (sources.prefix .packageBody)
      (readSpecification reader (sources.prefix .packageSpecification) {units := sources.units}).exports :=
    ⟨specified.2.typed, specificationValid⟩
  have typed := readBody_accepted_typed library reader
    (specification_prefix_valid sources valid .packageBody) _ framed _ specified.1 accepted
  exact main.main_meaning mainOther valid _ ⟨specified.2.typed, mainValid⟩ _ typed complete

/-- Arbitrary wrapper scratch locals remain arbitrary. The typed native wrapper
and original callee domains now carry Main's full imported-reader equation. -/
theorem package_main_native (library : ApplicationPackageCompletion.Library)
    (reader : BooleanElaboration.Native.Reader) (main : ApplicationPackageMain.BodyLibraries)
    (mainOther : ApplicationPackageMain.Calls) (other : Calls) (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable) :
    Native.analyzeBody.eval
      (Native.modelCallees (packageCalls library reader (main.calls mainOther) other)) locals =
      analyzeApplication (packageCalls library reader (main.model mainOther) other)
        (locals .bundle "sources") := by
  rw [Native.analyzeBody_meaning]
  exact package_main_imports library reader main mainOther other _ represented

namespace Current
open Packages.ProtectedObjects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers ScalarFunctions.ExpressionFunctions.PackageNative

attribute [local irreducible] Specification.readPackage PackageReaders.readUnit

/-- Install the complete current original specification and unit readers.
The caller supplies Main, source-policy and budget callbacks unchanged. -/
noncomputable def packageCalls (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (other : Calls) : Calls :=
  packageReaders reader file length cells base ambient other

/-- The real specification and unit guards supply Main's native frame and
metadata domains. Agreement is needed only at the reached original Main call. -/
theorem package_main_congr (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (other : Calls)
    (left right : Bundle → ParserState → PackageBindings.Metadata → AnalysisResult)
    (sources : Bundle) (represented : sources.Representable)
    (same : sources.Valid → ∀ (exports : ParserState) (info : PackageBindings.Metadata),
      ReaderFrame (sources.pool.take sources.used) exports → info.Typed →
      PackageBindings.completeMetadata ⟨1, sources.pool.take sources.used⟩ info = true →
      info.units = sources.units →
      left sources exports info = right sources exports info) :
    analyzeApplication {packageCalls reader file length cells base ambient other with packageMain := left} sources =
      analyzeApplication {packageCalls reader file length cells base ambient other with packageMain := right} sources := by
  apply analyze_main_congr (packageCalls reader file length cells base ambient other) left right sources
  intro layout
  dsimp only
  intro specificationValid accepted complete mainValid
  have valid : sources.Valid := ⟨represented, layout⟩
  have specified := Specification.readPackage_typed reader
    (specification_prefix_valid sources valid .packageSpecification)
    {units := sources.units} (specification_seed_typed sources represented)
  have framed : ReaderFrame (sources.prefix .packageBody)
      (Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units}).exports :=
    ⟨specified.2.typed, specificationValid⟩
  have typed := PackageReaders.readUnit_typed file length reader cells base ambient
    (sources.prefix .packageBody) _ _ (specification_prefix_valid sources valid .packageBody)
    framed specified.1 accepted
  have bodyUnits := readUnit_units reader file length cells base ambient
    (sources.prefix .packageBody) _ _ accepted
  have units := bodyUnits.trans (Specification.readPackage_units reader
    (sources.prefix .packageSpecification) {units := sources.units})
  exact same valid _ _ ⟨specified.2.typed, mainValid⟩ typed complete units

/-- The original wrapper command tree carries the reached Main agreement
without restricting scratch locals or replacing a protected body callback. -/
theorem package_main_native (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (other : Calls)
    (left right : Bundle → ParserState → PackageBindings.Metadata → AnalysisResult)
    (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (same : (locals .bundle "sources").Valid → ∀ (exports : ParserState) (info : PackageBindings.Metadata),
      ReaderFrame ((locals .bundle "sources").pool.take (locals .bundle "sources").used) exports → info.Typed →
      PackageBindings.completeMetadata ⟨1, (locals .bundle "sources").pool.take (locals .bundle "sources").used⟩ info = true →
      info.units = (locals .bundle "sources").units →
      left (locals .bundle "sources") exports info = right (locals .bundle "sources") exports info) :
    Native.analyzeBody.eval (Native.modelCallees
      {packageCalls reader file length cells base ambient other with packageMain := left}) locals =
      analyzeApplication {packageCalls reader file length cells base ambient other with packageMain := right}
        (locals .bundle "sources") := by
  rw [Native.analyzeBody_meaning]
  exact package_main_congr reader file length cells base ambient other left right _ represented same

end Current

end Silver.ApplicationAdmission
