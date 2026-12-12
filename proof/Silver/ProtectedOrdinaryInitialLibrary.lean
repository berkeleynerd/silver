module

public import Silver.ProtectedActionSuffixLibrary
public import Silver.ProtectedOrdinarySuffixSources
public import Silver.ApplicationPackageExportRows

@[expose] public section
noncomputable section

namespace Silver.ApplicationAdmission.Current
open Compose Compose.Expressions PackageBindings ApplicationUnits ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageExportRows ApplicationPackageNames
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Initializers
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Packages Packages.ProtectedObjects

attribute [local irreducible] BodyFrame.readBodyWith

/-- The native protected-header guard cannot retain an operation scope when
the source-derived protected component count is zero. -/
private theorem empty_component_scope {text : Text} {info : Metadata}
    (valid : validMetadata text info = true) (empty : info.protectedStateCount = 0) :
    info.protectedRoutineCount = 0 := by
  simp only [validMetadata, Bool.and_eq_true, and_assoc] at valid
  have header := valid.2.2.2.1
  unfold protectedHeaderValid at header
  simp only [Bool.and_eq_true] at header
  have scope := header.2
  by_cases absent : info.protectedObject = {}
  · simp only [absent, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at scope
    exact scope.1.2.1
  · simp only [absent, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at scope
    have positive : 0 < info.protectedStateCount := scope.1
    omega

/-- The initial callable library retains the source route that constructed
it. A protected route keeps every actual action row, its exact installation
history, and the footer that restores the public frame. The same prefix and
library pass through that footer and the later ordinary state declarations. -/
structure InitialLibrarySource {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (specified : Specification.ExportSource reader (sources.prefix .packageSpecification)
      {units := sources.units} parsed.specification)
    (p : Prefix) (library : RoutineLibrary) : Prop where
  route :
    let file := OriginalFile.packed sources .packageBody
    let completion := PackageReaders.completionCalls file length reader cells base
    let step := Completion.step (MainPhysical.expression file) completion
    let text := sources.prefix .packageBody
    let out := BodyFrame.readBody step text parsed.actionOuter.globals parsed.actionOuter.info
    (parsed.actionOuter.info.protectedObject = {} ∧ parsed.history.before = parsed.actionOuter ∧
      p = {} ∧ library = .empty) ∨
    (parsed.actionOuter.info.protectedObject ≠ {} ∧
      parsed.history.before = ⟨out.globals, out.info, .objects⟩ ∧
      ∃ saved inner rows ended,
        BodyFrame.Entry text parsed.actionOuter.globals parsed.actionOuter.info saved inner ∧
        BodyFrame.Completions step text inner saved rows ended ∧ ended.globals.position ≠ 0 ∧
        ended.info.completed = parsed.actionOuter.info.protectedRoutineCount ∧
        rows.length = parsed.actionOuter.info.protectedRoutineCount ∧
        sameName (metadataText text) ended.info.protectedObject (BodyFrame.footerName text ended.globals.position) = true ∧
        out.info = {ended.info with protectedBodyEnd := BodyFrame.footerName text ended.globals.position} ∧
        let consumed := tokenAfter text (BodyFrame.footerName text ended.globals.position).after (.symbol ";")
        parsed.actionOuter.globals.position < consumed ∧
        out.globals = {parsed.actionOuter.globals with position := consumed} ∧
        ActionRuntime.LibraryHistory file completion
          (Mixed.ControlNative.PackageBody.ordinaryCalls file length reader cells base)
          (sources.prefix .packageSpecification) parsed.specification specified.seeds
          {} .empty rows p library ∧ PrefixFacts ended.info p library)

/-- The actual Current route constructs both the source history and callable
prefix at the ordinary routine loop. Its single specification witness supplies
the seeds used by every protected installation and the subsequent ordinary fold. -/
theorem ParsedPackage.ordinary_initial_library_source {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (valid : sources.Valid) :
    ∃ specified : Specification.ExportSource reader (sources.prefix .packageSpecification)
        {units := sources.units} parsed.specification,
      ∃ p library, InitialLibrarySource parsed specified p library ∧
        PrefixFacts parsed.sourceSuffix.routinesStart.info p library ∧ p.locals = [] ∧
        parsed.sourceSuffix.routinesStart.info.protectedRoutineCount ≤
          parsed.sourceSuffix.routinesStart.info.completed := by
  let file := OriginalFile.packed sources .packageBody
  let suffix := parsed.sourceSuffix
  have domains := parsed.native_domains valid
  have complete := parsed.complete
  simp only [completeMetadata, Bool.and_eq_true] at complete
  have metadata := complete.1.1.1
  have schema := parsed.body.info.stateSchema_valid domains.2.2 metadata
  have objects := PackageUnit.object_metadata suffix.declarations
  have route := parsed.source_route
  dsimp only at route
  rcases route with ⟨absent, ordinary⟩ | ⟨declared, body, protectedBody⟩
  · have header := PackageUnit.header_tables
      (PackageReaders.unitCalls file length reader cells base)
      (MainPhysical.Application.unitLocals ambient (sources.prefix .packageBody)
        parsed.specification.exports parsed.specification.info)
    have owner : parsed.actionOuter.info.protectedObject = parsed.specification.info.protectedObject := header.1
    have completed : parsed.actionOuter.info.completed = parsed.specification.info.completed := header.2.2.2.2.2.2
    have components : parsed.actionOuter.info.protectedStateCount = parsed.specification.info.protectedStateCount :=
      header.2.2.2.2.1
    have original := parsed.ordinary_specification (owner.symm.trans absent)
    have accepted : (readSpecification reader (sources.prefix .packageSpecification)
        {units := sources.units}).exports.position ≠ 0 := by
      rw [original]
      exact parsed.specificationAccepted
    have specRows := (specification_rows reader (sources.prefix .packageSpecification)
      {units := sources.units} accepted).1
    rw [original] at specRows
    have initialCount : suffix.routinesStart.info.completed = 0 :=
      (congrArg Metadata.completed objects).trans
        ((congrArg (fun state : UnitState => state.info.completed) ordinary).trans
          (completed.trans specRows.completed))
    have initialComponents : suffix.routinesStart.info.protectedStateCount = 0 :=
      (congrArg Metadata.protectedStateCount objects).trans
        ((congrArg (fun state : UnitState => state.info.protectedStateCount) ordinary).trans
          (components.trans specRows.protectedStates))
    have retained := PackageUnit.routine_prefix
      (base := PackageReaders.unitCalls file length reader cells base)
      (expression := MainPhysical.expression file)
      (calls := PackageReaders.completionCalls file length reader cells base) suffix.completions
    have finalComponents : parsed.body.info.protectedStateCount = 0 :=
      retained.stateScope.trans initialComponents
    have scope : suffix.routinesStart.info.protectedRoutineCount = 0 :=
      retained.routineScope.symm.trans (empty_component_scope metadata finalComponents)
    obtain ⟨specified⟩ := parsed.export_source valid
    refine ⟨specified, {}, .empty, ?_, PrefixFacts.initial _ initialCount, rfl, ?_⟩
    · exact ⟨.inl ⟨absent, ordinary, rfl, rfl⟩⟩
    · rw [scope]
      exact Nat.zero_le _
  · obtain ⟨saved, inner, rows, ended, entry, history, live, completed, count, named, footer, advanced, restored⟩ :=
      body.source
    obtain ⟨specified, p, library, actionHistory, prior, noLocals⟩ :=
      parsed.action_library valid entry history live
    have linked := actionHistory.entriesLinked RoutineLibrary.empty_entriesLinked rfl
    have shape : parsed.history.before.info.protectedStateCount = parsed.history.before.info.states.length ∧
        parsed.history.before.info.completed = parsed.history.before.info.protectedRoutineCount ∧
        parsed.history.before.info.completed ≤ parsed.history.before.info.routines.length := by
      rw [protectedBody]
      exact body.prefix_shape
    have before : PrefixFacts parsed.history.before.info p library := by
      rw [protectedBody, footer]
      exact prior.protected_footer _
    have installed := PackageUnit.object_callable_prefix
      (base := PackageReaders.unitCalls file length reader cells base)
      (expression := MainPhysical.expression file)
      (calls := PackageReaders.completionCalls file length reader cells base)
      suffix.declarations suffix.completions metadata domains.2.2 schema shape.1
      (Nat.le_of_eq shape.2.1) shape.2.2 before linked
    refine ⟨specified, p, library, ?_, installed, noLocals, ?_⟩
    · exact ⟨.inr ⟨declared, protectedBody, saved, inner, rows, ended, entry, history, live,
        completed, count, named, footer, advanced, restored, actionHistory, prior⟩⟩
    · rw [objects]
      exact Nat.le_of_eq shape.2.1.symm

/-- The callable projection remains available to consumers that do not need
the retained action inventory. It uses the very same constructed library. -/
theorem ParsedPackage.ordinary_initial_library {sources : Bundle}
    {length : (OriginalFile.packed sources .packageBody).prefixBytes.length ≤ maxSourceLength}
    {reader cells base ambient calls result}
    (parsed : ParsedPackage reader (.packed sources .packageBody) length cells base ambient calls sources result)
    (valid : sources.Valid) :
    ∃ p library, PrefixFacts parsed.sourceSuffix.routinesStart.info p library ∧
      p.locals = [] ∧
      parsed.sourceSuffix.routinesStart.info.protectedRoutineCount ≤
        parsed.sourceSuffix.routinesStart.info.completed := by
  obtain ⟨_, p, library, _, ready, empty, scope⟩ := parsed.ordinary_initial_library_source valid
  exact ⟨p, library, ready, empty, scope⟩

end Silver.ApplicationAdmission.Current
