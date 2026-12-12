module

public import Silver.ProtectedOrdinaryRoutineSource
public import Silver.ProtectedActionPrefix

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinaryRuntime
open Compose Compose.Expressions Predicate PackageBindings ApplicationPackages ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageFrameLayout
open ApplicationPackageRoutineSources ApplicationPackageSourceEffects
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Occurrence.Mixed.ControlNative
open ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open Initializers

/-- The Current ordinary arm retains its physical output, scan, return and
footer stages together with the executable chosen from those source bytes. -/
structure Installation where
  locals : InitializationFrame
  ready : InitializationFrame
  returned : ApplicationScan
  result : Completion.Result
  code : RoutineCode

def Installation.body (i : Installation) (file : OriginalFile) (declarationCalls : OrdinaryCalls)
    (h : PackageHeader) (seeds : List ConstantSeed) (env : Statements.Environment)
    (out : CompletionResult) : Mixed.PackageBody.Body :=
  i.code.body file h (begun declarationCalls file.prefixBytes i.locals) i.ready seeds env i.returned
    ((out.info.routineAt out.info.completed).effects out.info)

structure Installation.Original (i : Installation) (workers : ConditionNative.Reached.PhysicalWorkers)
    (file : OriginalFile) (calls : Completion.Calls) (declarationCalls : OrdinaryCalls)
    (globals : ParserState) (info : Metadata) (specText : Silver.Source) (specResult : SpecificationResult)
    (seeds : List ConstantSeed) (env : Statements.Environment) (out : CompletionResult) : Prop where
  localsRead : let h := packageHeader file.prefixBytes globals info
    enteredLocals calls.ordinary file.prefixBytes h h.catalog {frame := h.frame} = some i.locals
  outputsRead : let h := packageHeader file.prefixBytes globals info
    Completion.installOutputs calls file.prefixBytes h h.catalog
      (begun calls.ordinary file.prefixBytes i.locals) = some i.ready
  valid : calls.ordinary.primitives.validState file.prefixBytes i.ready.frame = true
  returned : let h := packageHeader file.prefixBytes globals info
    Completion.checkedReturn calls file.prefixBytes h (Completion.context calls h i.ready)
      (Completion.bodyScan calls file.prefixBytes h i.ready) = some i.returned
  closing : Completion.checkedEnding calls file.prefixBytes globals
    (packageHeader file.prefixBytes globals info) i.returned = some i.result
  installed : out = i.result.install (packageHeader file.prefixBytes globals info) globals
  prelude : OrdinarySource.PreludeSource i.code.init file declarationCalls
    (packageHeader file.prefixBytes globals info) i.locals i.ready specText (ActionSource.exportView specResult)
    seeds env.functions info.stateSchema
  source : let h := packageHeader file.prefixBytes globals info
    OrdinarySource.FullRoutineSource workers i.code file h
      (begun declarationCalls file.prefixBytes i.locals) i.ready seeds env info.stateSchema i.returned i.result.value
      ((out.info.routineAt out.info.completed).effects out.info)
  formed : let h := packageHeader file.prefixBytes globals info
    Formed (PackageSeed.context h.signature.info specText.length specResult.exports h.frame)
      (PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
        (routineInputs h.signature.info h.item) seeds) i.code.init.declarations
  discharged : let h := packageHeader file.prefixBytes globals info
    let s := begun declarationCalls file.prefixBytes i.locals
    let ctx := PackageSeed.context h.signature.info specText.length specResult.exports h.frame
    let first := PackageSeed.facts h.signature.info specText.length specResult.exports h.frame
      (routineInputs h.signature.info h.item) seeds
    Predicate.discharged (initializerChecks ctx first i.code.init.declarations ++
      OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) i.code.init.outputs) = true

/-- The actual Current footer installs the exact callee and acquisition
fields. An ordinary procedure retains its full runtime summary and direct
uses, for either incoming caller-validity flag. -/
theorem Installation.Original.metadata {i workers file calls declarationCalls globals info specText specResult seeds env out}
    (original : Installation.Original i workers file calls declarationCalls globals info specText specResult seeds env out)
    (outside : (packageHeader file.prefixBytes globals info).inAction = false)
    (room : (packageHeader file.prefixBytes globals info).index - 1 <
      (packageHeader file.prefixBytes globals info).signature.info.routines.length) :
    let h := packageHeader file.prefixBytes globals info
    (out.info.routineAt out.info.completed).directCallees = i.returned.directCallees ∧
      (out.info.routineAt out.info.completed).acquiresProtected = i.returned.acquiresProtected ∧
      (h.item.kind = .procedure →
        (out.info.routineAt out.info.completed).effectSummary = i.returned.completedEffects ∧
        out.info.directUses = h.signature.info.directUses.union i.returned.completedEffects.directUses) := by
  let h := packageHeader file.prefixBytes globals info
  rw [original.installed]
  have scan := Completion.stored_scan original.closing room
  refine ⟨scan.1, scan.2, ?_⟩
  intro kind
  have stored : i.result.value.runtimeEffects = some i.returned.completedEffects := by
    simpa [outside] using Completion.ending_procedure_effects kind original.closing
  constructor
  · rw [i.result.installed_routine h globals room]
    change i.result.value.runtimeEffects.getD h.item.effectSummary = _
    exact congrArg (fun value => value.getD h.item.effectSummary) stored
  · change (match i.result.value.runtimeEffects with
      | none => h.signature.info.directUses
      | some effects => h.signature.info.directUses.union effects.directUses) = _
    rw [stored]

/-- The new procedure dispatch uses the ordinary runtime summary from this
Current footer, with the signature and state effects of its installed row. -/
private theorem current_procedure_slot {calls : Completion.Calls} {text globals returned}
    {result : Completion.Result} {h : PackageHeader} {out : CompletionResult}
    {schema : StateSchema} {library : RoutineLibrary} {body : Mixed.PackageBody.Body}
    (ending : Completion.checkedEnding calls text globals h returned = some result)
    (installed : out = result.install h globals) (outside : h.inAction = false)
    (room : h.index - 1 < h.signature.info.routines.length)
    (position : out.info.completed = library.environment.signatures.length + 1)
    (signature : body.signature = h.item.signature h.signature.info)
    (effects : body.effects = (out.info.routineAt out.info.completed).effects out.info)
    (summary : h.item.kind = .procedure → body.summary = ProcedureEffects.Summary.ofExit
      returned.scan.outputOnInvalid returned.scan.facts.path) :
    ProcedureSlot out.info (body.extend schema library) out.info.completed := by
  subst out
  intro isProcedure
  have row := result.installed_routine h globals room
  have kind : h.item.kind = .procedure := (congrArg Routine.kind row).symm.trans isProcedure
  obtain ⟨sig, procedure⟩ : ∃ sig, body.signature = .procedure sig := by
    rw [signature, Routine.signature, kind]
    exact ⟨_, rfl⟩
  let entry : ProcedureEntry := ⟨sig, body.effects, body.summary, body.dispatch schema⟩
  have recorded : ((result.install h globals).info.routineAt (result.install h globals).info.completed).effectSummary =
      returned.completedEffects := by
    simpa [outside] using Completion.installed_procedure_effects kind ending room
  refine ⟨entry, ?_, procedure.symm.trans (signature.trans (result.installed_signature h globals room).symm),
    (summary kind).trans (congrArg ProcedureEffects.ofMetadata recorded).symm, effects⟩
  rw [position, body.extend_entry, Mixed.PackageBody.Body.procedureEntry, procedure]

/-- A successful Current ordinary block selects and installs its checked
source execution. The scalar prefix and shared library advance together;
all earlier dispatches retain their meaning on their complete raw domains. -/
theorem physical_library {file : OriginalFile} {length reader cells base globals info expression}
    {specText : Silver.Source} {specInfo : Metadata} {specResult : SpecificationResult}
    (specified : Specification.ExportSource reader specText specInfo specResult)
    (acceptedSpec : specResult.exports.position ≠ 0)
    (specValid : ValidText specText) (specTyped : specInfo.Typed)
    (physical : ConditionNative.Reached.PhysicalLibrary) (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText specResult.exports.scalarNames file.prefixBytes globals info)
    (header : ActionSource.HeaderSource file.prefixBytes globals info)
    (outside : (packageHeader file.prefixBytes globals info).inAction = false)
    (writes : CompletedFunctionWrites (packageHeader file.prefixBytes globals info).signature.info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary}
    (prior : PrefixFacts info p library) (noLocals : p.locals = []) (started : file.first ≤ globals.position)
    (ordinary : ¬selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (positive : (Completion.run expression (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes globals info).globals.position ≠ 0) :
    let calls := PackageReaders.completionCalls file length reader cells base
    let declarationCalls := PackageBody.ordinaryCalls file length reader cells base
    let h := packageHeader file.prefixBytes globals info
    let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
    let out := Completion.run expression calls file.prefixBytes globals info
    ∃ i : Installation,
      i.Original physical.toPhysicalWorkers file calls declarationCalls globals info specText specResult specified.seeds env out ∧
      let body := i.body file declarationCalls h specified.seeds env out
      let next := body.extend info.stateSchema library
      PrefixFacts out.info (p.appendRoutine (ordinarySlot next out.info out.info.completed)) next ∧
      (∀ id, id ≤ info.completed → next.environment.functions id = library.environment.functions id ∧
        next.environment.procedures id = library.environment.procedures id) ∧
      ∀ world, world.Fits → ∀ captured, info.stateSchema.Fits captured →
        ∀ args, ArgumentsFit body.signature.inputTypes args →
        body.run world captured args = some (body.total info.stateSchema world captured args) := by
  let calls := PackageReaders.completionCalls file length reader cells base
  let declarationCalls := PackageBody.ordinaryCalls file length reader cells base
  let h := packageHeader file.prefixBytes globals info
  let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
  let out := Completion.run expression calls file.prefixBytes globals info
  obtain ⟨room, _, _, _, result, parsed, installed⟩ := Completion.accepted_arm positive
  have block : Completion.ordinary calls file.prefixBytes globals h = some result := by
    simpa only [Completion.arm, ite_eq_right ordinary] using parsed
  obtain ⟨locals, ready, returned, decls, outputs, checked, ret, ending⟩ := Completion.ordinary_source block
  obtain ⟨code, prelude, source, formed, discharged⟩ :=
    OrdinarySource.ordinary_code specified acceptedSpec specValid specTyped physical valid size history header
      (env := env) prior noLocals schemaValid started room outside writes decls outputs checked ret ending
  have signedTables := readSignature_tables file.prefixBytes globals info
  have slot : h.index - 1 < h.signature.info.routines.length := by
    change info.completed + 1 - 1 < (readSignature file.prefixBytes globals info true).info.routines.length
    rw [Nat.add_one_sub_one, signedTables.lengths.2]
    exact room
  let i : Installation := ⟨locals, ready, returned, result, code⟩
  have original : i.Original physical.toPhysicalWorkers file calls declarationCalls globals info
      specText specResult specified.seeds env out := by
    refine ⟨decls, outputs, checked, ret, ending, installed, prelude, ?_, formed, discharged⟩
    change OrdinarySource.FullRoutineSource physical.toPhysicalWorkers code file h
      (begun declarationCalls file.prefixBytes locals) ready specified.seeds env info.stateSchema returned result.value
      ((out.info.routineAt out.info.completed).effects out.info)
    rw [show out = result.install h globals from installed, Completion.installed_effects h result slot]
    exact source
  let body := i.body file declarationCalls h specified.seeds env out
  let next := body.extend info.stateSchema library
  have callable : ProcedureCall.Callable env info.stateSchema :=
    ⟨ScalarProcedures.LocalTable.empty_valid, prior.typed, prior.localOn.footprints, prior.validProcedures⟩
  have sound : body.Sound info.stateSchema := original.source.sound prior.valid callable schemaValid
  have writeFrame : body.WriteFrame := original.source.writes prior.validProcedures
  have locality : body.LocalOn info.stateSchema := original.source.localOn prior.valid callable schemaValid
  obtain ⟨advance, _, states, tables, _⟩ := Completion.accepted_tables positive
  have schema : out.info.stateSchema = info.stateSchema := state_schema_equal states
  have covered : body.effects.CoveredBy info.stateSchema := by
    rw [← schema]
    exact (out.info.routineAt out.info.completed).effects_covered out.info
  have sig : (out.info.routineAt out.info.completed).signature out.info = h.item.signature h.signature.info := by
    rw [show out = result.install h globals from installed]
    exact result.installed_signature h globals slot
  have members : next.effects = ApplicationPackageCalls.completedEnvironment out.info := by
    rw [appended_environment tables states advance room]
    change library.effects ++ [⟨h.item.signature h.signature.info,
      (out.info.routineAt out.info.completed).effects out.info⟩] = _
    rw [prior.members, signatureEffects, sig]
  have typed : next.environment.Typed out.info.stateSchema := schema.symm ▸
    Mixed.PackageBody.Body.extend_typed prior.typed schemaValid covered sound writeFrame locality
  have localLibrary := body.extend_localOn prior.localOn schemaValid covered
  have count : library.environment.signatures.length = info.completed := by
    rw [prior.localOn.footprints.1, List.length_map, prior.members, ApplicationPackageCalls.completedEnvironment,
      List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt room)]
  have kept (id : Nat) (bound : id ≤ info.completed) :=
    body.extend_previous info.stateSchema library (count.symm ▸ bound)
  have procedures : next.ValidProcedures out.info.stateSchema := by
    rw [schema]
    exact body.extend_procedures prior.validProcedures schemaValid covered sound writeFrame locality
  have atLast : out.info.completed = library.environment.signatures.length + 1 := by rw [advance, count]
  have last : ProcedureSlot out.info next out.info.completed :=
    current_procedure_slot ending installed outside slot atLast rfl rfl (fun kind => by
      change invocationSummary h returned = _
      rw [invocationSummary, ite_eq_left kind])
  have procedureSlots := prior.procedureSlots.successor tables states advance
    (fun id bound => body.extend_keeps_entry info.stateSchema library (count.symm ▸ bound)) last
  refine ⟨i, original, Completion.current_successor prior next positive members typed localLibrary
    (fun id bound => (kept id bound).1) procedures procedureSlots, kept, ?_⟩
  intro world permitted captured fit args allowed
  exact (body.total_reached schemaValid covered sound writeFrame locality permitted fit allowed).1

end Silver.Packages.ProtectedObjects.OrdinaryRuntime
