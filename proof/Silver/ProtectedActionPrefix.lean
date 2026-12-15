module

public import Silver.ProtectedCompletionTables
public import Silver.ProtectedCompletionEffects
public import Silver.ScalarExpressionFunctionPackageNativeSuccessor
public import Silver.ScalarCallPackageLibrary

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose Predicate PackageBindings ApplicationPackageDeclarations ApplicationPackageBodies
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative
open ScalarFunctions.Occurrence

/-- The current completion supplies the ordinal, declaration tables and
read-only function condition used by the generic scalar-prefix step. The new
library contributes its checked dispatch, including protected procedures. -/
theorem current_successor {text globals info expression calls p old}
    (before : PrefixFacts info p old) (library : RoutineLibrary)
    (present : (Completion.run expression calls text globals info).globals.position ≠ 0)
    (members : library.effects = ApplicationPackageCalls.completedEnvironment
      (Completion.run expression calls text globals info).info)
    (typed : library.environment.Typed (Completion.run expression calls text globals info).info.stateSchema)
    (locality : library.environment.LocalOn library.effects)
    (kept : ∀ id, id ≤ info.completed → library.environment.functions id = old.environment.functions id)
    (procedures : library.ValidProcedures (Completion.run expression calls text globals info).info.stateSchema)
    (procedureSlots : ProcedureSlots (Completion.run expression calls text globals info).info library) :
    let out := Completion.run expression calls text globals info
    PrefixFacts out.info (p.appendRoutine (ordinarySlot library out.info out.info.completed)) library := by
  obtain ⟨next, available, states, tables, readOnly⟩ := Completion.accepted_tables present
  obtain ⟨safe, count, reads, slots, agree⟩ := ordinary_prefix_step before.length next available tables states
    before.valid before.reads before.slots before.agrees members typed locality kept readOnly
  exact ⟨safe, count, reads, slots, members, typed, locality, agree, procedures, procedureSlots⟩

/-- A protected procedure occupies its actual completed ordinal with the
signature, private effects and empty runtime summary installed by the current
footer. No condition on the incoming summary or validity flag is needed. -/
theorem action_procedure_slot {calls : Calls} {text globals returned result} {h : PackageHeader}
    {out : CompletionResult} {schema : StateSchema} {library : RoutineLibrary} {body : Mixed.PackageBody.Body}
    (ending : Completion.checkedEnding calls text globals h returned = some result)
    (installed : out = result.install h globals) (inside : h.inAction = true)
    (room : h.index - 1 < h.signature.info.routines.length)
    (position : out.info.completed = library.environment.signatures.length + 1)
    (signature : body.signature = h.item.signature h.signature.info)
    (effects : body.effects = (out.info.routineAt out.info.completed).effects out.info)
    (summary : body.summary = ProcedureEffects.ofMetadata ({} : ProcedureBindings.EffectSummary)) :
    ProcedureSlot out.info (body.extend schema library) out.info.completed := by
  subst out
  intro isProcedure
  have row := result.installed_routine h globals room
  have kind : h.item.kind = .procedure := (congrArg Routine.kind row).symm.trans isProcedure
  obtain ⟨sig, procedure⟩ : ∃ sig, body.signature = .procedure sig := by
    rw [signature, Routine.signature, kind]
    exact ⟨_, rfl⟩
  let entry : ProcedureEntry := ⟨sig, body.effects, body.summary, body.dispatch schema⟩
  have normalized := (Completion.installed_action_effects kind inside ending room).1
  refine ⟨entry, ?_, procedure.symm.trans (signature.trans (result.installed_signature h globals room).symm),
    summary.trans (congrArg ProcedureEffects.ofMetadata normalized.symm), effects⟩
  rw [position, body.extend_entry, Mixed.PackageBody.Body.procedureEntry, procedure]

end Silver.Packages.ProtectedObjects.Completion
