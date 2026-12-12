module

public import Silver.ProtectedActionRoutineSource
public import Silver.ProtectedActionPrefix

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionRuntime
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageRoutineSources ApplicationPackageSourceEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers ActionSource

/-- One current protected operation retains its physical initializer, body,
return and footer stages, and the code chosen from those same source bytes. -/
structure Installation where
  locals : InitializationFrame
  ready : InitializationFrame
  returned : ApplicationScan
  result : Completion.Result
  code : RoutineCode

def Installation.body (i : Installation) (file : OriginalFile) (calls : Completion.Calls)
    (h : PackageHeader) (seeds : List ConstantSeed) (env : Statements.Environment)
    (out : CompletionResult) : Mixed.PackageBody.Body :=
  ActionRuntime.body i.code file calls h (begun calls.ordinary file.prefixBytes i.locals) i.ready
    seeds env ((out.info.routineAt out.info.completed).effects out.info)

structure Installation.Original (i : Installation) (file : OriginalFile) (calls : Completion.Calls)
    (declarationCalls : OrdinaryCalls)
    (row : BodyFrame.OperationRow) (specText : Silver.Source) (specResult : SpecificationResult)
    (seeds : List ConstantSeed) (env : Statements.Environment) : Prop where
  localsRead : let h := packageHeader file.prefixBytes row.before row.info
    enteredLocals calls.ordinary file.prefixBytes h h.catalog {frame := h.frame} = some i.locals
  outputsRead : let h := packageHeader file.prefixBytes row.before row.info
    Completion.installOutputs calls file.prefixBytes h h.catalog
      (begun calls.ordinary file.prefixBytes i.locals) = some i.ready
  valid : calls.ordinary.primitives.validState file.prefixBytes i.ready.frame = true
  returned : let h := packageHeader file.prefixBytes row.before row.info
    Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h i.ready)
      (Completion.bodyScan calls file.prefixBytes h i.ready) = some i.returned
  closing : Completion.checkedEnding calls file.prefixBytes row.before
    (packageHeader file.prefixBytes row.before row.info) i.returned = some i.result
  installed : row.result = i.result.install (packageHeader file.prefixBytes row.before row.info) row.before
  prelude : i.code.init.Original file declarationCalls (packageHeader file.prefixBytes row.before row.info)
    i.locals i.ready specText (exportView specResult) seeds env.functions row.info.stateSchema
  source : let h := packageHeader file.prefixBytes row.before row.info
    ActionRuntime.Source i.code file calls h (begun calls.ordinary file.prefixBytes i.locals) i.ready
      seeds env row.info.stateSchema (Completion.bodyScan calls file.prefixBytes h i.ready) i.result.value
      ((row.result.info.routineAt row.result.info.completed).effects row.result.info)
  formed : let h := packageHeader file.prefixBytes row.before row.info
    Formed (PackageSeed.context h.signature.info specText.length specResult.exports h.frame)
      (PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
        (routineInputs h.signature.info h.item) seeds) i.code.init.declarations
  discharged : let h := packageHeader file.prefixBytes row.before row.info
    let s := begun calls.ordinary file.prefixBytes i.locals
    let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
      (routineInputs h.signature.info h.item) seeds
    Predicate.discharged (initializerChecks ctx first i.code.init.declarations ++
      OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState row.info.stateSchema)) i.code.init.outputs) = true

/-- Completing this actual action installs its checked execution and exact
reset summary at the new ordinal. Earlier callable slots keep their meaning.
All legal caller validity flags, private stores and input vectors are covered. -/
theorem physical_library {file : OriginalFile} {length reader cells base expression row}
    {specText : Silver.Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineSources specText specResult.exports.scalarNames file.prefixBytes row.before row.info)
    (operation : Completion.Operation expression (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes row)
    (schemaValid : row.info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (prior : PrefixFacts row.info p library) (noLocals : p.locals = []) (started : file.first ≤ row.before.position) :
    let calls := PackageReaders.completionCalls file length reader cells base
    let h := packageHeader file.prefixBytes row.before row.info
    let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
    ∃ i : Installation,
      i.Original file calls (PackageBody.ordinaryCalls file length reader cells base)
        row specText specResult specified.seeds env ∧
      let body := i.body file calls h specified.seeds env row.result
      let next := body.extend row.info.stateSchema library
      CheckedAction row.info.stateSchema body ∧
      PrefixFacts row.result.info (p.appendRoutine (ordinarySlot next row.result.info row.result.info.completed)) next ∧
      (∀ id, id ≤ row.info.completed → next.environment.functions id = library.environment.functions id ∧
        next.environment.procedures id = library.environment.procedures id) := by
  let calls := PackageReaders.completionCalls file length reader cells base
  let h := packageHeader file.prefixBytes row.before row.info
  let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
  have live : (Completion.run expression calls file.prefixBytes row.before row.info).globals.position ≠ 0 := by
    rw [← operation.selected]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt operation.progress)
  obtain ⟨room, _, _, _, _⟩ := Completion.accepted_arm live
  have header := operation_header_source operation history.frame
  obtain ⟨result, locals, ready, returned, decls, outputs, checked, ret, ending, installed, _⟩ := operation.source
  obtain ⟨code, prelude, source, formed, discharged⟩ := action_code specified acceptedSpec specValid specTyped
    valid size history header (env := env) prior noLocals schemaValid started room operation.locked
    decls outputs checked ret ending
  have signedTables := readSignature_tables file.prefixBytes row.before row.info
  have slot : h.index - 1 < h.signature.info.routines.length := by
    change row.info.completed + 1 - 1 < (readSignature file.prefixBytes row.before row.info true).info.routines.length
    rw [Nat.add_one_sub_one, signedTables.lengths.2]
    exact room
  let i : Installation := ⟨locals, ready, returned, result, code⟩
  have original : i.Original file calls (PackageBody.ordinaryCalls file length reader cells base)
      row specText specResult specified.seeds env := by
    refine ⟨decls, outputs, checked, ret, ending, installed, prelude, ?_, formed, discharged⟩
    change ActionRuntime.Source code file calls h (begun calls.ordinary file.prefixBytes locals) ready
      specified.seeds env row.info.stateSchema (Completion.bodyScan calls file.prefixBytes h ready) result.value
      ((row.result.info.routineAt row.result.info.completed).effects row.result.info)
    rw [installed, Completion.installed_effects h result slot]
    exact source
  let body := i.body file calls h specified.seeds env row.result
  let next := body.extend row.info.stateSchema library
  obtain ⟨advance, _, states, tables, readOnly⟩ := Completion.accepted_tables live
  rw [← operation.selected] at advance states tables readOnly
  have schema : row.result.info.stateSchema = row.info.stateSchema := state_schema_equal states
  have callable : ProcedureCall.Callable env row.info.stateSchema :=
    ⟨ScalarProcedures.LocalTable.empty_valid, prior.typed, prior.localOn.footprints, prior.validProcedures⟩
  have covered : body.effects.CoveredBy row.info.stateSchema := by
    rw [← schema]
    exact (row.result.info.routineAt row.result.info.completed).effects_covered row.result.info
  have readonly : h.item.kind = .function → body.effects.writes = [] := by
    intro kind
    apply readOnly
    rw [installed, result.installed_routine h row.before slot]
    exact kind
  have safe : CheckedAction row.info.stateSchema body :=
    original.source.checked prior.valid callable schemaValid covered readonly
  have sig : (row.result.info.routineAt row.result.info.completed).signature row.result.info =
      h.item.signature h.signature.info := by
    rw [installed]
    exact result.installed_signature h row.before slot
  have members : next.effects = ApplicationPackageCalls.completedEnvironment row.result.info := by
    rw [appended_environment tables states advance room]
    change library.effects ++ [⟨h.item.signature h.signature.info,
      (row.result.info.routineAt row.result.info.completed).effects row.result.info⟩] = _
    rw [prior.members, signatureEffects, sig]
  have typed : next.environment.Typed row.result.info.stateSchema := schema.symm ▸
    Mixed.PackageBody.Body.extend_typed prior.typed schemaValid covered safe.sound safe.writes safe.locality
  have locality := body.extend_localOn prior.localOn schemaValid covered
  have count : library.environment.signatures.length = row.info.completed := by
    rw [prior.localOn.footprints.1, List.length_map, prior.members, ApplicationPackageCalls.completedEnvironment,
      List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt room)]
  have kept (id : Nat) (bound : id ≤ row.info.completed) :=
    body.extend_previous row.info.stateSchema library (count.symm ▸ bound)
  have procedures : next.ValidProcedures row.result.info.stateSchema := by
    rw [schema]
    exact body.extend_procedures prior.validProcedures schemaValid covered safe.sound safe.writes safe.locality
  have atLast : row.result.info.completed = library.environment.signatures.length + 1 := by rw [advance, count]
  have last : ProcedureSlot row.result.info next row.result.info.completed :=
    Completion.action_procedure_slot ending installed operation.locked slot atLast rfl rfl rfl
  have slots := prior.procedureSlots.successor tables states advance
    (fun id bound => body.extend_keeps_entry row.info.stateSchema library (count.symm ▸ bound)) last
  have nextFacts := Completion.current_successor prior next live
    (operation.selected ▸ members) (operation.selected ▸ typed) locality
    (fun id bound => (kept id bound).1) (operation.selected ▸ procedures) (operation.selected ▸ slots)
  rw [← operation.selected] at nextFacts
  exact ⟨i, original, safe, nextFacts, kept⟩

end Silver.Packages.ProtectedObjects.ActionRuntime
