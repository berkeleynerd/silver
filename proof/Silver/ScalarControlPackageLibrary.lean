module

public import Silver.ScalarControlPackageRoutineSource

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Compose.Expressions Predicate Packages PackageBindings ApplicationPackages ApplicationPackageFrameLayout
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageObjectRows
open ApplicationPackageRoutineSources ApplicationPackageSourceEffects ExpressionFunctions ExpressionFunctions.PackageNative Initializers

/-- An ordinary library entry retains the physical stages selecting its
source body and the executable interpretation installed for that body. -/
structure Installation where
  locals : InitializationFrame
  ready : InitializationFrame
  returned : ApplicationScan
  arm : ArmResult
  code : RoutineCode

def Installation.body (i : Installation) (file : OriginalFile) (c : OrdinaryCalls) (h : PackageHeader)
    (seeds : List ConstantSeed) (env : Statements.Environment) (out : CompletionResult) : Mixed.PackageBody.Body :=
  i.code.body file h (begun c file.prefixBytes i.locals) i.ready seeds env i.returned ((out.info.routineAt out.info.completed).effects out.info)

structure Installation.Original (i : Installation) (file : OriginalFile) (c : OrdinaryCalls) (globals : ParserState)
    (info : Metadata) (specText : Source) (specEnd : SpecificationState) (seeds : List ConstantSeed)
    (env : Statements.Environment) (out : CompletionResult) : Prop where
  localsRead : let h := packageHeader file.prefixBytes globals info
    enteredLocals c file.prefixBytes h h.catalog {frame := h.frame} = some i.locals
  outputsRead : let h := packageHeader file.prefixBytes globals info
    installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes i.locals) = some i.ready
  valid : c.primitives.validState file.prefixBytes i.ready.frame = true
  returned : let h := packageHeader file.prefixBytes globals info
    checkedReturn c file.prefixBytes h.catalog h (completionContextOf c.primitives i.ready (decide (h.item.kind = .procedure)))
      (bodyScan c file.prefixBytes h h.catalog i.ready) = some i.returned
  closing : checkedEnding c file.prefixBytes globals (packageHeader file.prefixBytes globals info) i.returned = some i.arm
  installed : out = i.arm.install (packageHeader file.prefixBytes globals info) globals
  prelude : i.code.init.Original file c (packageHeader file.prefixBytes globals info) i.locals i.ready specText specEnd seeds env.functions info.stateSchema
  source : let h := packageHeader file.prefixBytes globals info
    i.code.Source file h (begun c file.prefixBytes i.locals) i.ready seeds env info.stateSchema i.returned i.arm
      ((out.info.routineAt out.info.completed).effects out.info)
  formed : let h := packageHeader file.prefixBytes globals info
    Formed (PackageSeed.context h.signature.info specText.length specEnd.exports h.frame)
      (PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame (routineInputs h.signature.info h.item) seeds)
      i.code.init.declarations
  discharged : let h := packageHeader file.prefixBytes globals info
    let s := begun c file.prefixBytes i.locals
    let ctx := PackageSeed.context h.signature.info specText.length specEnd.exports h.frame
    let entry := PackageSeed.facts h.signature.info specText.length specEnd.exports h.frame (routineInputs h.signature.info h.item) seeds
    Predicate.discharged (initializerChecks ctx entry i.code.init.declarations ++
      OutputPrefix.schemas s.frame 0 (env.functions.bodies (initialState info.stateSchema)) i.code.init.outputs) = true

/-- The original physical arm constructs its next library. On every fitting
source invocation the new dispatch's total adapter agrees with the actual
initializers, body and chosen result. Earlier dispatches retain their meaning. -/
theorem physical_ordinary_library {file : OriginalFile} {length reader cells base globals info expression}
    {specText : Source} {specStart specEnd : SpecificationState} {specRows : List SpecificationItem}
    (specified : SpecificationInventories reader specText specStart specRows (.ready specEnd))
    (specValid : ValidText specText) (specFrame : ReaderFrame specText specStart.exports)
    (specOrder : FrameOrder specStart.exports) (specEmpty : specStart.exports.scalarNames = [])
    (valid : file.Valid) (size : ValidText file.prefixBytes)
    (history : RoutineFrameFacts specText specEnd.exports.scalarNames file.prefixBytes globals info)
    (schemaValid : info.stateSchema.Valid) {p : Prefix} {library : RoutineLibrary} (prior : PrefixFacts info p library)
    (noLocals : p.locals = []) (started : file.first ≤ globals.position)
    (ordinary : ¬selected file.prefixBytes (packageHeader file.prefixBytes globals info))
    (positive : (run expression (ordinaryCalls file length reader cells base) file.prefixBytes globals info).globals.position ≠ 0) :
    let c := ordinaryCalls file length reader cells base
    let h := packageHeader file.prefixBytes globals info
    let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
    let out := run expression c file.prefixBytes globals info
    ∃ i : Installation, i.Original file c globals info specText specEnd (specificationSeeds specRows) env out ∧
      let body := i.body file c h (specificationSeeds specRows) env out
      let next := body.extend info.stateSchema library
      PrefixFacts out.info (p.appendRoutine (ordinarySlot next out.info out.info.completed)) next ∧
      (∀ id, id ≤ info.completed → next.environment.functions id = library.environment.functions id ∧
        next.environment.procedures id = library.environment.procedures id) ∧
      ∀ world, world.Fits → ∀ captured, info.stateSchema.Fits captured → ∀ args, ArgumentsFit body.signature.inputTypes args →
        body.run world captured args = some (body.total info.stateSchema world captured args) := by
  let c := ordinaryCalls file length reader cells base
  let h := packageHeader file.prefixBytes globals info
  let env : Statements.Environment := ⟨p, ScalarProcedures.LocalTable.empty, library⟩
  let out := run expression c file.prefixBytes globals info
  obtain ⟨room, signed, _, present, _⟩ := accepted_arm positive
  obtain ⟨arm, locals, ready, returned, decls, outputs, checked, ret, ending, installed⟩ := ordinary_completion ordinary positive
  obtain ⟨code, prelude, source, formed, discharged⟩ := ordinary_code specified specValid specFrame specOrder specEmpty valid size history
    (env := env) prior noLocals schemaValid started room signed present decls outputs checked ret ending
  let i : Installation := ⟨locals, ready, returned, arm, code⟩
  have original : i.Original file c globals info specText specEnd (specificationSeeds specRows) env out := by
    refine ⟨decls, outputs, checked, ret, ending, installed, prelude, ?_, formed, discharged⟩
    change code.Source file h (begun c file.prefixBytes locals) ready _ env info.stateSchema returned arm ((out.info.routineAt out.info.completed).effects out.info)
    rw [show out = arm.install h globals from installed]
    exact source
  let body := i.body file c h (specificationSeeds specRows) env out
  let next := body.extend info.stateSchema library
  have callable : ProcedureCall.Callable env info.stateSchema := ⟨ScalarProcedures.LocalTable.empty_valid, prior.typed, prior.localOn.footprints, prior.validProcedures⟩
  have sound : body.Sound info.stateSchema := original.source.sound prior.valid callable schemaValid
  have writes : body.WriteFrame := original.source.writes prior.validProcedures
  have locality : body.LocalOn info.stateSchema := original.source.localOn prior.valid callable schemaValid
  obtain ⟨advance, _, states, tables, _⟩ := accepted_tables positive
  have schema : out.info.stateSchema = info.stateSchema := state_schema_equal states
  have covered : body.effects.CoveredBy info.stateSchema := by
    rw [← schema]
    exact (out.info.routineAt out.info.completed).effects_covered out.info
  have signedTables := readSignature_tables file.prefixBytes globals info
  have slot : h.index - 1 < h.signature.info.routines.length := by
    change info.completed + 1 - 1 < (readSignature file.prefixBytes globals info true).info.routines.length
    rw [Nat.add_one_sub_one, signedTables.lengths.2]; exact room
  have sig : (out.info.routineAt out.info.completed).signature out.info = h.item.signature h.signature.info := by
    rw [show out = arm.install h globals from installed]
    exact arm.installed_signature h globals slot
  have members : next.effects = ApplicationPackageCalls.completedEnvironment out.info := by
    rw [appended_environment tables states advance room]
    change library.effects ++ [⟨h.item.signature h.signature.info, (out.info.routineAt out.info.completed).effects out.info⟩] =
      _ ++ [signatureEffects out.info (out.info.routineAt out.info.completed)]
    rw [prior.members, signatureEffects, sig]
  have typed : next.environment.Typed out.info.stateSchema := schema.symm ▸ Mixed.PackageBody.Body.extend_typed prior.typed schemaValid covered sound writes locality
  have localLibrary := body.extend_localOn prior.localOn schemaValid covered
  have count : library.environment.signatures.length = info.completed := by
    rw [prior.localOn.footprints.1, List.length_map, prior.members, ApplicationPackageCalls.completedEnvironment,
      List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt room)]
  have kept (id : Nat) (bound : id ≤ info.completed) := body.extend_previous info.stateSchema library (count.symm ▸ bound)
  have procedures : next.ValidProcedures out.info.stateSchema := by
    rw [schema]
    exact body.extend_procedures prior.validProcedures schemaValid covered sound writes locality
  have atLast : out.info.completed = library.environment.signatures.length + 1 := by rw [advance, count]
  have last : ProcedureSlot out.info next out.info.completed :=
    ordinary_procedure_slot (body := body) ending installed slot atLast rfl rfl (fun kind => by
      change invocationSummary h returned = _
      rw [invocationSummary, ite_eq_left kind])
  have procedureSlots := prior.procedureSlots.successor tables states advance
    (fun id bound => body.extend_keeps_entry info.stateSchema library (count.symm ▸ bound)) last
  refine ⟨i, original, (ordinary_successor prior next ordinary positive members typed localLibrary
    (fun id bound => (kept id bound).1) procedures procedureSlots).2, kept, ?_⟩
  intro world permitted captured fit args allowed
  exact (body.total_reached schemaValid covered sound writes locality permitted fit allowed).1

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
