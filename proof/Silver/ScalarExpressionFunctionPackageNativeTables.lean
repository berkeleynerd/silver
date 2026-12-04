module

public import Silver.ScalarExpressionFunctionPackageNativeSuccessor
public import Silver.ScalarCallPackageLibrary

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Predicate Packages Occurrence ApplicationPackageDeclarations ApplicationPackageBodies

private theorem ArmResult.stored {text : Source} {globals : ParserState} {info : PackageBindings.Metadata} (room : info.completed < info.routines.length)
    (a : ArmResult) :
    let h := packageHeader text globals info
    let out := a.install h globals
    out.info.completed = info.completed + 1 ∧ out.info.states = info.states ∧
      CompletedTables info out.info ∧ out.info.routineAt out.info.completed = a.routine h := by
  let h := packageHeader text globals info
  have signed : CompletedTables info h.signature.info := readSignature_tables text globals info
  have within : info.completed < h.signature.info.routines.length := by rw [signed.lengths.2]; exact room
  have unchanged : routineDeclaration (a.routine h) = routineDeclaration h.item := rfl
  have preserved := SignatureTables.map_set_same routineDeclaration h.signature.info.routines
    (h.index - 1) (a.routine h) {} unchanged
  refine ⟨rfl, readSignature_states text globals info true,
    ⟨⟨signed.declared, signed.outside⟩, preserved.trans signed.routineDeclarations, ?_⟩, ?_⟩
  · intro i different
    change (h.signature.info.routines.set (info.completed + 1 - 1) (a.routine h))[i]? = info.routines[i]?
    rw [Nat.add_one_sub_one, List.getElem?_set_ne different.symm, signed.otherRoutines i different]
  · exact a.installed_routine h globals (by change info.completed + 1 - 1 < _; simpa only [Nat.add_one_sub_one] using within)

theorem arm_progress {text globals h expression calls arm}
    (parsed : implementation.eval expression calls text globals h = some arm) :
    globals.position < arm.following ∧ (h.item.kind = .function → arm.writes = PackageBindings.emptyStateSet) := by
  change (if selected text h then Arm.expression else .ordinary ordinaryTree).eval expression calls text globals h = some arm at parsed
  by_cases chosen : selected text h
  · rw [ite_eq_left chosen] at parsed
    change expressionResult globals _ = some arm at parsed
    unfold expressionResult at parsed
    split at parsed
    · contradiction
    · rename_i advances
      cases parsed
      exact ⟨Nat.lt_of_not_ge advances, fun _ => rfl⟩
  · rw [ite_eq_right chosen] at parsed
    change ordinaryBody calls text globals h h.catalog = some arm at parsed
    obtain ⟨_, _, _, _, _, _, returned, closed⟩ := ordinary_source parsed
    obtain ⟨progress, _, stored⟩ := checkedEnding_source closed
    rw [stored]
    exact ⟨progress, fun function => ordinary_function_read_only function returned⟩

theorem ArmResult.installed_signature (arm : ArmResult) (h : PackageHeader) (globals : ParserState)
    (room : h.index - 1 < h.signature.info.routines.length) :
    let out := arm.install h globals
    (out.info.routineAt out.info.completed).signature out.info = h.item.signature h.signature.info := by
  dsimp only
  rw [arm.installed_routine h globals room]
  rfl

/-- At the newly completed ordinal, the executable procedure entry has the
signature, private footprint and runtime summary of the original footer. -/
theorem ordinary_procedure_slot {c : OrdinaryCalls} {text globals returned arm} {h : PackageHeader}
    {out : CompletionResult} {schema : StateSchema} {library : RoutineLibrary} {body : Mixed.PackageBody.Body}
    (ending : checkedEnding c text globals h returned = some arm) (installed : out = arm.install h globals)
    (room : h.index - 1 < h.signature.info.routines.length)
    (position : out.info.completed = library.environment.signatures.length + 1)
    (signature : body.signature = h.item.signature h.signature.info)
    (effects : body.effects = (out.info.routineAt out.info.completed).effects out.info)
    (summary : h.item.kind = .procedure → body.summary = ProcedureEffects.Summary.ofExit
      returned.scan.outputOnInvalid returned.scan.facts.path) :
    ProcedureSlot out.info (body.extend schema library) out.info.completed := by
  subst out
  intro isProcedure
  have row := arm.installed_routine h globals room
  have kind : h.item.kind = .procedure := (congrArg PackageBindings.Routine.kind row).symm.trans isProcedure
  obtain ⟨sig, procedure⟩ : ∃ sig, body.signature = .procedure sig := by
    rw [signature, PackageBindings.Routine.signature, kind]
    exact ⟨_, rfl⟩
  let entry : ProcedureEntry := ⟨sig, body.effects, body.summary, body.dispatch schema⟩
  refine ⟨entry, ?_, procedure.symm.trans (signature.trans (arm.installed_signature h globals room).symm),
    (summary kind).trans (installed_procedure_summary kind ending room), effects⟩
  rw [position, body.extend_entry, Mixed.PackageBody.Body.procedureEntry, procedure]

/-- The positive native exit installs the next ordinal and its summary on
both arms. Even a block-bodied function must pass the write check at return. -/
theorem accepted_tables {text globals info expression calls}
    (present : (run expression calls text globals info).globals.position ≠ 0) :
    let out := run expression calls text globals info
    out.info.completed = info.completed + 1 ∧ out.info.completed ≤ out.info.routines.length ∧
      out.info.states = info.states ∧ CompletedTables info out.info ∧
      let item := out.info.routineAt out.info.completed
      item.kind = .function → (item.effects out.info).writes = [] := by
  obtain ⟨room, _, _, _, arm, parsed, result⟩ := accepted_arm present
  obtain ⟨next, states, tables, row⟩ := arm.stored (text := text) (globals := globals) room
  rw [result]
  refine ⟨next, ?_, states, tables, ?_⟩
  · rw [tables.lengths.2, next]
    exact room
  · dsimp only
    rw [row]
    intro kind
    have empty := (arm_progress parsed).2 kind
    change (arm.install (packageHeader text globals info) globals).info.effectCells arm.writes = []
    rw [empty]
    simp [PackageBindings.Metadata.effectCells, ApplicationPackageEffects.emptyStateSet_get]

/-- The ordinary execution contributes its newly built library, its typing,
locality and preservation of earlier dispatch. Every native table, ordinal
and read-only result needed to append its scalar slot follows from the run. -/
theorem ordinary_successor {text globals info expression calls p old}
    (before : PrefixFacts info p old) (library : RoutineLibrary)
    (ordinary : ¬selected text (packageHeader text globals info))
    (present : (run expression calls text globals info).globals.position ≠ 0)
    (members : library.effects = ApplicationPackageCalls.completedEnvironment (run expression calls text globals info).info)
    (typed : library.environment.Typed (run expression calls text globals info).info.stateSchema)
    (locality : library.environment.LocalOn library.effects)
    (kept : ∀ id, id ≤ info.completed → library.environment.functions id = old.environment.functions id)
    (procedures : library.ValidProcedures (run expression calls text globals info).info.stateSchema)
    (procedureSlots : ProcedureSlots (run expression calls text globals info).info library) :
    let out := run expression calls text globals info
    let h := packageHeader text globals info
    (∃ arm locals ready returned, enteredLocals calls text h h.catalog {frame := h.frame} = some locals ∧
      installOutputs calls text h h.catalog (begun calls text locals) = some ready ∧
      calls.primitives.validState text ready.frame = true ∧
      checkedReturn calls text h.catalog h (completionContextOf calls.primitives ready (decide (h.item.kind = .procedure))) (bodyScan calls text h h.catalog ready) = some returned ∧
      checkedEnding calls text globals h returned = some arm ∧ out = arm.install h globals) ∧
    PrefixFacts out.info (p.appendRoutine (ordinarySlot library out.info out.info.completed)) library := by
  obtain ⟨next, available, states, tables, readOnly⟩ := accepted_tables present
  obtain ⟨safe, count, reads, slots, agree⟩ := ordinary_prefix_step before.length next available tables states
    before.valid before.reads before.slots before.agrees members typed locality kept readOnly
  exact ⟨ordinary_completion ordinary present, ⟨safe, count, reads, slots, members, typed, locality, agree, procedures, procedureSlots⟩⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
