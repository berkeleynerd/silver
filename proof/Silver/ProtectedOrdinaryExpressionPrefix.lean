module

public import Silver.ProtectedOrdinaryExpressionSource
public import Silver.ProtectedActionPrefix
public import Silver.ScalarExpressionFunctionPackageInvocation

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Compose.Expressions Predicate Packages ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageInitializers ApplicationPackageFrameLayout ApplicationPackageRoutineSources
open ApplicationPackageFormalStorage ApplicationPackageRoutineClosedFrames
open ScalarFunctions ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence ScalarFunctions.Initializers

/-- Every expression completion contributes its actual checked result to the
callable prefix. The specification constants and private state origins come
from Current source histories, including a preceding protected declaration. -/
theorem expression_prefix_step {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {prior : Prefix}
    (safe : prior.Valid info.stateSchema) (count : prior.routines.length = info.completed) (stored : prior.StoredReads info)
    (started : file.first ≤ globals.position)
    {grammars : ParseContext → Visibility.Catalog → Readers file.prefixBytes}
    (grammatical : let h := packageHeader file.prefixBytes globals info
      (grammars h.context h.catalog).Original (callerAt h.context))
    (grammarShape : let h := packageHeader file.prefixBytes globals info
      ClosedFunctionContext h.context → PackageShape.ReadersShape (grammars h.context h.catalog))
    {out} (complete : readPackageCompletion file grammars globals info prior = some out) :
    let h := packageHeader file.prefixBytes globals info
    ∃ body, readPackage file grammars globals info prior = some body ∧
      let routine := h.function file prior body (routineInputs h.signature.info h.item)
        (specified.seeds.map ConstantSeed.initializer)
      let next := prior.appendRoutine (some routine)
      routine.signature.Valid ∧ next.Valid out.info.stateSchema ∧ next.routines.length = out.info.completed ∧
      next.StoredReads out.info ∧ ∀ frame, next.bodies frame (.packageFunction out.info.completed) = some (routine.atFrame frame) := by
  let h := packageHeader file.prefixBytes globals info
  let inputs := routineInputs h.signature.info h.item
  let seeds := specified.seeds.map ConstantSeed.initializer
  obtain ⟨body, parsed, length, table⟩ := readPackageCompletion_stored started grammatical count stored complete inputs seeds
  obtain ⟨sig, sound⟩ := original_expression_function specified acceptedSpec specValid specTyped
    history schemaValid safe started grammatical parsed
  have localReads := original_expression_local specified acceptedSpec specValid specTyped history schemaValid safe count stored
    started grammatical grammarShape parsed
  obtain ⟨sameBody, accepted, result⟩ := Option.map_eq_some_iff.mp complete
  have equal := Option.some.inj (accepted.symm.trans parsed)
  subst sameBody
  have states : out.info.states = info.states := by
    rw [← result]
    exact readSignature_states file.prefixBytes globals info true
  have schema := state_schema_equal states
  refine ⟨body, parsed, sig, ?_, length, table, ?_⟩
  · rw [schema]
    apply Prefix.appendRoutine_valid safe
    · intro f selected
      cases selected
      exact sound
    · intro f selected
      cases selected
      exact localReads
  · intro frame
    let routine := h.function file prior body inputs seeds
    have completed : out.info.completed = prior.routines.length + 1 := by
      simpa only [Prefix.appendRoutine, List.length_append, List.length_singleton] using length.symm
    rw [completed]
    exact prior.appendRoutine_new (some routine) frame

/-- The selected expression source installs the same function into both
dispatch views, with all earlier procedures and their source slots retained. -/
theorem matched_expression_library {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source}
    {specInfo : PackageBindings.Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (before : PrefixFacts info p library) (started : file.first ≤ globals.position)
    {out : CompletionResult}
    (completed : readMatchedPackageCompletion file globals info p valid history.reader history.typed = some out) :
    let h := packageHeader file.prefixBytes globals info
    let readers := h.sourceReaders file p valid (packageHeader_frame valid history.reader history.typed)
    ∃ body start close, readPackage file (fun _ _ => readers) globals info p = some body ∧
      BodyAt readers (callerAt h.context) h.frame.position body start close ∧
      out = h.finish globals body.after (h.bodyReads body) ∧
      (∀ check ∈ body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
        (initialFlow h.context) h.item.resultDomain, check.InFragment) ∧
      let f := h.function file p body (routineInputs h.signature.info h.item)
        (specified.seeds.map ConstantSeed.initializer)
      let next := f.extend info.stateSchema library
      f.signature.Valid ∧ PrefixFacts out.info (p.appendRoutine (some f)) next ∧
      ∀ frame, info.stateSchema.Fits frame → ∀ values, ArgumentsFit f.signature.formals values →
        let result := next.environment.functions (library.environment.signatures.length + 1) frame values
        f.run frame values = some result ∧ f.signature.result.Contains result := by
  let h := packageHeader file.prefixBytes globals info
  let readers := h.sourceReaders file p valid (packageHeader_frame valid history.reader history.typed)
  let grammars := fun (_ : ParseContext) (_ : Visibility.Catalog) => readers
  let inputs := routineInputs h.signature.info h.item
  let seeds := specified.seeds.map ConstantSeed.initializer
  have grammatical := h.sourceReaders_original p original valid (packageHeader_frame valid history.reader history.typed)
  have shaped (closed : ClosedFunctionContext h.context) :=
    h.sourceReaders_shape p valid (packageHeader_frame valid history.reader history.typed) closed
  obtain ⟨body, start, close, parsed, spelling, result, checks⟩ :=
    readMatchedPackageCompletion_source original valid history.reader history.typed started completed
  obtain ⟨same, accepted, signature, safeNext, countNext, storedNext, _⟩ :=
    expression_prefix_step (grammars := grammars) specified acceptedSpec specValid specTyped history
      schemaValid before.valid before.length before.reads started grammatical shaped completed
  have equal := Option.some.inj (accepted.symm.trans parsed)
  subst same
  obtain ⟨slot, parsedSlot, slotsNext, effects⟩ := readPackageCompletion_tables (grammars := grammars)
    started grammatical before.length before.slots completed library before.members inputs seeds
  have equal := Option.some.inj (parsedSlot.symm.trans parsed)
  subst slot
  let f := h.function file p body inputs seeds
  let next := f.extend info.stateSchema library
  have states : out.info.states = info.states := result ▸ readSignature_states file.prefixBytes globals info true
  have schema : out.info.stateSchema = info.stateSchema := state_schema_equal states
  have current : some f ∈ (p.appendRoutine (some f)).routines := by simp [Prefix.appendRoutine]
  have sound := safeNext.packageBodies f current
  have locality := safeNext.packageLocalOn f current
  rw [schema] at sound locality
  have headerSchema : h.signature.info.stateSchema = info.stateSchema :=
    state_schema_equal (readSignature_states file.prefixBytes globals info true)
  have covered : f.effects.CoveredBy info.stateSchema := by
    rw [← headerSchema]
    apply PackageFunction.source_effects_covered (info := h.signature.info)
      (f := f) (routine := h.finishedItem body.after (h.bodyReads body))
    simp only [f, PackageHeader.function, PackageHeader.finishedItem, PackageBindings.Routine.effects]
  have values (frame) (fit : info.stateSchema.Fits frame) (args)
      (permitted : ArgumentsFit f.signature.formals args) :=
    PackageFunction.extend_reached library schemaValid covered locality sound fit permitted
  have eligible := (readPackage_source (grammars := grammars) started grammatical parsed).1
  have size := signatures_length before.localOn before.members (Nat.le_of_lt eligible.1) before.length
  have agree := before.agrees.expression (f := f) size (fun frame fit args allowed => (values frame fit args allowed).1)
  refine ⟨body, start, close, parsed, spelling, result, checks, signature,
    ⟨safeNext, countNext, storedNext, slotsNext, effects, ?_, f.extend_localOn info.stateSchema before.localOn,
      ?_, ?_, ?_⟩, values⟩
  · rw [schema]
    exact PackageFunction.extend_typed before.typed schemaValid covered locality sound
  · rw [schema]
    exact agree
  · rw [schema]
    intro id entry found
    exact RoutineLibrary.nextProcedure_valid before.validProcedures (next := none) (fun _ bad => nomatch bad) found
  · have fields := finish_package_fields eligible body.after (h.bodyReads body)
    have tables : CompletedTables info out.info := by rw [result]; exact fields.2.2.2.2
    have next : out.info.completed = info.completed + 1 := by rw [result]; exact fields.2.1
    have lastRow : out.info.routineAt (info.completed + 1) = h.finishedItem body.after (h.bodyReads body) := by
      rw [result]
      exact fields.2.2.2.1
    apply before.procedureSlots.successor tables states next
    · intro id earlier
      have apart : id ≠ library.environment.signatures.length + 1 := by
        rw [size, before.length]
        omega
      simp only [PackageFunction.extend, RoutineLibrary.nextProcedure, apart, ↓reduceIte]
    · intro kind
      rw [next, lastRow] at kind
      change h.item.kind = .procedure at kind
      exact nomatch eligible.2.2.2.2.1.symm.trans kind

end Silver.Packages.ProtectedObjects.OrdinarySource
