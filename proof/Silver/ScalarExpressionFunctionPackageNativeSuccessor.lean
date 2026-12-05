module

public import Silver.ScalarExpressionFunctionPackageMixedPrefix
public import Silver.ScalarExpressionFunctionPackagePrefixNative

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageRoutineSources
open ApplicationPackageInitializers ApplicationPackageObjectRows ApplicationPackageFrameLayout

/-- At a completed procedure ordinal, the executable entry carries the
signature, runtime summary and private footprint stored in the native row. -/
def ProcedureSlot (info : PackageBindings.Metadata) (library : RoutineLibrary) (id : Nat) : Prop :=
  let row := info.routineAt id
  row.kind = .procedure → ∃ entry, library.procedureAt id = some entry ∧
    RoutineSignature.procedure entry.signature = row.signature info ∧
    entry.summary = ProcedureEffects.ofMetadata row.effectSummary ∧ entry.effects = row.effects info

def ProcedureSlots (info : PackageBindings.Metadata) (library : RoutineLibrary) : Prop :=
  ∀ id, 0 < id → id ≤ info.completed → ProcedureSlot info library id

theorem ProcedureSlots.earlier {before after : PackageBindings.Metadata} {old library : RoutineLibrary}
    (prior : ProcedureSlots before old) (tables : CompletedTables before after) (states : after.states = before.states)
    {id : Nat} (positive : 0 < id) (within : id ≤ before.completed)
    (kept : library.procedureAt id = old.procedureAt id) : ProcedureSlot after library id := by
  have different : id - 1 ≠ before.completed := by omega
  have row : after.routineAt id = before.routineAt id := by
    simp only [PackageBindings.Metadata.routineAt, List.getD_eq_getElem?_getD, tables.otherRoutines _ different]
  intro kind
  obtain ⟨entry, selected, signature, summary, effects⟩ := prior id positive within (by simpa only [row] using kind)
  refine ⟨entry, kept.trans selected, ?_, ?_, ?_⟩
  · rw [row, signature_stable tables.declared]
    exact signature
  · simpa only [row] using summary
  · simpa only [row, PackageBindings.Routine.effects, PackageBindings.Metadata.effectCells,
      PackageBindings.Metadata.stateAt, states] using effects

theorem ProcedureSlots.successor {before after : PackageBindings.Metadata} {old library : RoutineLibrary}
    (prior : ProcedureSlots before old) (tables : CompletedTables before after) (states : after.states = before.states)
    (next : after.completed = before.completed + 1)
    (kept : ∀ id, id ≤ before.completed → library.procedureAt id = old.procedureAt id)
    (last : ProcedureSlot after library after.completed) : ProcedureSlots after library := by
  intro id positive within
  by_cases earlier : id ≤ before.completed
  · exact prior.earlier tables states positive earlier (kept id earlier)
  · have atLast : id = after.completed := by omega
    simpa only [atLast] using last

/-- The same completed ordinals are visible through scalar expression calls and
through the shared package library used by ordinary statements. -/
structure PrefixFacts (info : PackageBindings.Metadata) (p : Prefix) (library : RoutineLibrary) : Prop where
  valid : p.Valid info.stateSchema
  length : p.routines.length = info.completed
  reads : p.StoredReads info
  slots : p.PackageSlots info
  members : library.effects = ApplicationPackageCalls.completedEnvironment info
  typed : library.environment.Typed info.stateSchema
  localOn : library.environment.LocalOn library.effects
  agrees : p.RunsIn info.stateSchema library
  validProcedures : library.ValidProcedures info.stateSchema
  procedureSlots : ProcedureSlots info library

/-- Before the first original routine completion, neither callable view has
an installed routine. Specification signatures may already be present; only
the source-derived completed count must be zero. -/
theorem PrefixFacts.initial (info : PackageBindings.Metadata) (empty : info.completed = 0) :
    PrefixFacts info {} .empty := by
  refine ⟨Prefix.empty_valid _, ?_, Prefix.empty_storedReads _, Prefix.empty_packageSlots _,
    ?_, SharedEnvironment.empty_typed _, SharedEnvironment.empty_localOn, Prefix.empty_runsIn _ _,
    RoutineLibrary.empty_validProcedures _, ?_⟩
  · exact empty.symm
  · simp only [RoutineLibrary.empty, ApplicationPackageCalls.completedEnvironment, empty,
      List.take_zero, List.map_nil]
  · intro id positive within
    omega

noncomputable def readAt (file : OriginalFile) (globals : ParserState) (info : PackageBindings.Metadata)
    (p : Prefix) (calls : OrdinaryCalls) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) : CompletionResult :=
  let h := packageHeader file.prefixBytes globals info
  run (reachedExpression file h p valid (packageHeader_frame valid framed typed)) calls file.prefixBytes globals info

theorem selected_eligible {text globals info expression calls}
    (chosen : selected text (packageHeader text globals info))
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    (packageHeader text globals info).Eligible text info := by
  obtain ⟨room, header, range, frame, _⟩ := accepted_arm present
  exact ⟨room, header, range, frame, chosen⟩

/-- A successful native expression branch supplies the matched declaration
parse used to construct its routine, with the complete native return state. -/
theorem matched_of_native {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {p : Prefix} (calls : OrdinaryCalls) (original : file.Valid) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes globals) (typed : info.Typed) (started : file.first ≤ globals.position)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (readAt file globals info p calls valid framed typed).globals.position ≠ 0) :
    readMatchedPackageCompletion file globals info p valid framed typed = some (readAt file globals info p calls valid framed typed) := by
  have equation := source_expression_dispatch (prior := p) calls original valid framed typed started (selected_eligible chosen present)
  change readAt file globals info p calls valid framed typed = _ at equation
  cases parsed : readMatchedPackageCompletion file globals info p valid framed typed with
  | none =>
    rw [parsed] at equation
    exact False.elim (present (congrArg (fun (out : CompletionResult) => out.globals.position) equation))
  | some out =>
    rw [parsed] at equation
    exact congrArg some equation.symm

/-- Execute one expression completion selected by the original procedure.
The declaration history, every recorded check and both callable environments
follow from its positive original result at the package loop cursor. -/
theorem expression_successor_read {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source} {specStart specEnd : SpecificationState}
    {specRows : List SpecificationItem} (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary} (before : PrefixFacts info p library)
    (calls : OrdinaryCalls) (started : file.first ≤ globals.position)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (readAt file globals info p calls valid history.framed history.typed).globals.position ≠ 0) :
    let h := packageHeader file.prefixBytes globals info
    let out := readAt file globals info p calls valid history.framed history.typed
    let readers := h.sourceReaders file p valid (packageHeader_frame valid history.framed history.typed)
    RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes out.globals out.info ∧
      ∃ body start close, readPackage file (fun _ _ => readers) globals info p = some body ∧
        BodyAt readers (callerAt h.context) h.frame.position body start close ∧
        out = h.finish globals body.after (h.bodyReads body).stateReads ∧
        (∀ check ∈ body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
          (initialFlow h.context) h.item.resultDomain, check.InFragment) ∧
        let f := h.function file p body (routineInputs h.signature.info h.item) ((specificationSeeds specRows).map ConstantSeed.initializer)
        let ordinary := f.extend info.stateSchema library
        f.signature.Valid ∧ PrefixFacts out.info (p.appendRoutine (some f)) ordinary ∧
        ∀ frame, info.stateSchema.Fits frame → ∀ args, ArgumentsFit f.signature.formals args →
          let value := ordinary.environment.functions (library.environment.signatures.length + 1) frame args
          f.run frame args = some value ∧ f.signature.result.Contains value := by
  let h := packageHeader file.prefixBytes globals info
  let out := readAt file globals info p calls valid history.framed history.typed
  have room := (selected_eligible chosen present).1
  have matched := matched_of_native calls original valid history.framed history.typed started chosen present
  obtain ⟨body, start, close, parsed, source, output, checks, signature, safe, count, reads, slots, members, typed, localOn, _, values⟩ :=
    matched_package_entry_read specified specValid specFrame specOrder specEmpty original valid history schemaValid
      before.valid before.length before.reads before.slots before.members before.typed before.localOn started matched
  let f := h.function file p body (routineInputs h.signature.info h.item) ((specificationSeeds specRows).map ConstantSeed.initializer)
  have retained := congrArg (fun (result : CompletionResult) => result.info.states) output
  have states : out.info.states = info.states := retained.trans (readSignature_states file.prefixBytes globals info true)
  have schema : out.info.stateSchema = info.stateSchema := state_schema_equal states
  have size := signatures_length before.localOn before.members (Nat.le_of_lt room) before.length
  have agree := before.agrees.expression (f := f) size (fun frame fit args allowed => (values frame fit args allowed).1)
  refine ⟨expression_history_next original valid history started matched, body, start, close, parsed, source,
    output, checks, signature, ⟨safe, count, reads, slots, members, typed, localOn, ?_, ?_, ?_⟩, values⟩
  · rw [schema]
    exact agree
  · rw [schema]
    intro id entry found
    exact RoutineLibrary.nextProcedure_valid before.validProcedures (next := none) (fun _ bad => nomatch bad) found
  · have eligible := selected_eligible chosen present
    have fields := finish_package_fields eligible body.after (h.bodyReads body).stateReads
    have installed : out = h.finish globals body.after (h.bodyReads body).stateReads := output
    have tables : CompletedTables info out.info := by rw [installed]; exact fields.2.2.2.2
    have next : out.info.completed = info.completed + 1 := by rw [installed]; exact fields.2.1
    have lastRow : out.info.routineAt (info.completed + 1) = h.finishedItem body.after (h.bodyReads body).stateReads := by
      rw [installed]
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
      have functionKind : h.item.kind = .function := chosen.1
      exact nomatch functionKind.symm.trans kind

/-- Recover the existing prefix facts and all fitting invocations. -/
theorem expression_successor {file : OriginalFile} {globals : ParserState} {info : PackageBindings.Metadata}
    {reader : BooleanElaboration.Native.Reader} {specText : Source} {specStart specEnd : SpecificationState}
    {specRows : List SpecificationItem} (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (original : file.Valid) (valid : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary} (before : PrefixFacts info p library)
    (calls : OrdinaryCalls) (started : file.first ≤ globals.position)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (present : (readAt file globals info p calls valid history.framed history.typed).globals.position ≠ 0) :
    let h := packageHeader file.prefixBytes globals info
    let out := readAt file globals info p calls valid history.framed history.typed
    let readers := h.sourceReaders file p valid (packageHeader_frame valid history.framed history.typed)
    RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes out.globals out.info ∧
      ∃ body start close, BodyAt readers (callerAt h.context) h.frame.position body start close ∧
        out = h.finish globals body.after (h.bodyReads body).stateReads ∧
        (∀ check ∈ body.result.checks (callerAt h.context) (p.bodies (initialState h.signature.info.stateSchema))
          (initialFlow h.context) h.item.resultDomain, check.InFragment) ∧
        let f := h.function file p body (routineInputs h.signature.info h.item) ((specificationSeeds specRows).map ConstantSeed.initializer)
        let ordinary := f.extend info.stateSchema library
        f.signature.Valid ∧ PrefixFacts out.info (p.appendRoutine (some f)) ordinary ∧
        ∀ frame, info.stateSchema.Fits frame → ∀ args, ArgumentsFit f.signature.formals args →
          let value := ordinary.environment.functions (library.environment.signatures.length + 1) frame args
          f.run frame args = some value ∧ f.signature.result.Contains value := by
  obtain ⟨frame, body, start, close, _, facts⟩ :=
    expression_successor_read specified specValid specFrame specOrder specEmpty original valid history
      schemaValid before calls started chosen present
  exact ⟨frame, body, start, close, facts⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
