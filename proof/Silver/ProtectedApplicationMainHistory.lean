module

public import Silver.ApplicationAdmissionPackageComposition
public import Silver.ProtectedApplicationExports

@[expose] public section

/-! Main agreement at the actual reached Current package history. The history
is constructed after the specification and unit guards, before Main runs or
its result is accepted by the wrapper. -/
namespace Silver.ApplicationAdmission
open Compose ApplicationUnits ApplicationPackageDeclarations ApplicationPackageBodies

/-- Keep both specification guards, including its nonzero cursor. Rejected
source, budget, specification and unit paths never require Main agreement. -/
private theorem analyze_main_history_congr (calls : Calls)
    (left right : Bundle → ParserState → PackageBindings.Metadata → AnalysisResult)
    (sources : Bundle)
    (same : sources.Layout →
      let specification := calls.packageSpecification (sources.prefix .packageSpecification) {units := sources.units}
      let body := calls.packageBody (sources.prefix .packageBody) specification.exports specification.info
      specification.exports.position ≠ 0 →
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
          rw [same layout specificationGuard.1 specificationGuard.2
            bodyGuard.1.1 bodyGuard.1.2 bodyGuard.2]

namespace Current
open Packages.ProtectedObjects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers ScalarFunctions.ExpressionFunctions.PackageNative

attribute [local irreducible] Specification.readPackage Completion.run
  PackageReaders.completionCalls PackageReaders.unitCalls PackageReaders.readUnit
  MainPhysical.expression BodyFrame.readBodyWith

/-- The agreement receives the original initialized specification and full
package-unit history at the reached Main call. Main may return any result,
including rejection; no final acceptance or semantic PrefixFacts is assumed. -/
theorem package_main_history_congr (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (other : Calls)
    (left right : Bundle → ParserState → PackageBindings.Metadata → AnalysisResult)
    (sources : Bundle) (represented : sources.Representable)
    (same : sources.Valid → ∀ result
      (parsed : ParsedPackage reader file length cells base ambient
        {packageCalls reader file length cells base ambient other with packageMain := left} sources result),
      left sources parsed.specification.exports parsed.body.info =
        right sources parsed.specification.exports parsed.body.info) :
    analyzeApplication {packageCalls reader file length cells base ambient other with packageMain := left} sources =
      analyzeApplication {packageCalls reader file length cells base ambient other with packageMain := right} sources := by
  apply analyze_main_history_congr (packageCalls reader file length cells base ambient other) left right sources
  intro layout
  dsimp only
  intro specificationAccepted specificationValid accepted complete mainValid
  have valid : sources.Valid := ⟨represented, layout⟩
  let specification := Specification.readPackage reader (sources.prefix .packageSpecification) {units := sources.units}
  let body := PackageReaders.readUnit file length reader cells base ambient
    (sources.prefix .packageBody) specification.exports specification.info
  obtain ⟨specificationHistory, initialized⟩ := Specification.readPackage_initialized reader
    (specification_prefix_valid sources valid .packageSpecification) {units := sources.units}
    (specification_seed_typed sources represented) rfl rfl specificationAccepted
  obtain ⟨history⟩ := readUnit_history reader file length cells base ambient
    (sources.prefix .packageBody) specification.exports specification.info accepted
  let parsed : ParsedPackage reader file length cells base ambient
      {packageCalls reader file length cells base ambient other with packageMain := left} sources
      (left sources specification.exports body.info) :=
    ⟨specification, body, rfl, specificationAccepted, specificationValid,
      specificationHistory, initialized, rfl, accepted, history, complete, mainValid, rfl⟩
  exact same valid _ parsed

/-- The original native wrapper carries history-based Main agreement for
arbitrary scratch locals, including paths on which Main rejects. -/
theorem package_main_history_native (reader : BooleanElaboration.Native.Reader)
    (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (ambient : ApplicationNative.Locals) (other : Calls)
    (left right : Bundle → ParserState → PackageBindings.Metadata → AnalysisResult)
    (locals : ApplicationNative.Locals)
    (represented : (locals .bundle "sources").Representable)
    (same : (locals .bundle "sources").Valid → ∀ result
      (parsed : ParsedPackage reader file length cells base ambient
        {packageCalls reader file length cells base ambient other with packageMain := left}
        (locals .bundle "sources") result),
      left (locals .bundle "sources") parsed.specification.exports parsed.body.info =
        right (locals .bundle "sources") parsed.specification.exports parsed.body.info) :
    Native.analyzeBody.eval (Native.modelCallees
      {packageCalls reader file length cells base ambient other with packageMain := left}) locals =
      analyzeApplication {packageCalls reader file length cells base ambient other with packageMain := right}
        (locals .bundle "sources") := by
  rw [Native.analyzeBody_meaning]
  exact package_main_history_congr reader file length cells base ambient other left right _ represented same

end Current

end Silver.ApplicationAdmission
