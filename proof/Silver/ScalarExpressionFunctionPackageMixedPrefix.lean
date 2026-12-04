module

public import Silver.ScalarExpressionFunctionPackageSuccessor

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions
open Packages ApplicationPackageDeclarations ApplicationPackageBodies

/-- At every completed function ordinal, the scalar prefix and the ordinary
package library return the same value from the reached private frame. -/
def Prefix.RunsIn (p : Prefix) (schema : StateSchema) (library : RoutineLibrary) : Prop :=
  ∀ index f, p.routines[index]? = some (some f) → ∀ frame, schema.Fits frame →
    ∀ args, ArgumentsFit f.signature.formals args →
      f.run frame args = some (library.environment.functions (index + 1) frame args)

theorem Prefix.empty_runsIn (schema : StateSchema) (library : RoutineLibrary) : ({} : Prefix).RunsIn schema library := by
  intro i f found
  simp at found

theorem Prefix.RunsIn.append {p : Prefix} {schema : StateSchema} {before after : RoutineLibrary} {next : Option PackageFunction}
    (prior : p.RunsIn schema before)
    (kept : ∀ id, id ≤ p.routines.length → after.environment.functions id = before.environment.functions id)
    (last : ∀ f, next = some f → ∀ frame, schema.Fits frame → ∀ args, ArgumentsFit f.signature.formals args →
      f.run frame args = some (after.environment.functions (p.routines.length + 1) frame args)) :
    (p.appendRoutine next).RunsIn schema after := by
  intro i f found frame fits args permitted
  change (p.routines ++ [next])[i]? = some (some f) at found
  by_cases inside : i < p.routines.length
  · rw [List.getElem?_append_left inside] at found
    rw [kept (i + 1) inside]
    exact prior i f found frame fits args permitted
  · have room := (List.getElem?_eq_some_iff.mp found).1
    simp only [List.length_append, List.length_singleton] at room
    have eq : i = p.routines.length := by omega
    subst i
    exact last f (by simpa using found) frame fits args permitted

/-- This observes the newly constructed ordinary library. Its function may
execute mixed statements and initializers. Procedures occupy their native slot. -/
def ordinarySlot (library : RoutineLibrary) (info : PackageBindings.Metadata) (id : Nat) : Option PackageFunction :=
  let item := info.routineAt id
  match item.signature info with
  | .procedure _ => none
  | .function sig => some (PackageFunction.ofLibrary library item.formalFirst id sig (item.effects info))

private theorem ordinary_slot_facts {library : RoutineLibrary} {info : PackageBindings.Metadata} {id : Nat}
    (members : library.effects = ApplicationPackageCalls.completedEnvironment info)
    (typed : library.environment.Typed info.stateSchema) (locality : library.environment.LocalOn library.effects)
    (positive : 0 < id) (inside : id ≤ info.completed) (available : info.completed ≤ info.routines.length)
    (readOnly : let item := info.routineAt id; item.kind = .function → (item.effects info).writes = []) :
    let item := info.routineAt id
    let slot := ordinarySlot library info id
    PackageSlot info item slot ∧ ∀ f, slot = some f →
      f.reads = info.effectCells item.mayRead ∧
      (∀ frame, info.stateSchema.Fits frame → ∀ allowed, (f.atFrame frame).Sound allowed) ∧ f.LocalOn info.stateSchema ∧
      ∀ frame args, f.run frame args = some (library.environment.functions id frame args) := by
  let item := info.routineAt id
  cases kind : item.kind with
  | procedure =>
    have removed : ordinarySlot library info id = none := by
      change (match item.signature info with | .procedure _ => _ | .function _ => _) = _
      simp only [PackageBindings.Routine.signature, kind]
    rw [removed]
    exact ⟨kind, fun _ absent => nomatch absent⟩
  | function =>
    let sig : Signature := ⟨(item.formals info).map PackageBindings.Formal.domain, item.resultDomain⟩
    let f := PackageFunction.ofLibrary library item.formalFirst id sig (item.effects info)
    have actual : item.signature info = .function sig := by simp only [PackageBindings.Routine.signature, kind, sig]
    have installed : ordinarySlot library info id = some f := by
      change (match item.signature info with | .procedure _ => _ | .function _ => _) = _
      rw [actual]
    have row := ApplicationPackageCalls.completedEnvironment_lookup info id positive inside available
    change lookupRoutine (ApplicationPackageCalls.completedEnvironment info) id = some ⟨item.signature info, item.effects info⟩ at row
    rw [← members, actual] at row
    obtain ⟨safe, localOn⟩ := PackageFunction.ofLibrary_valid (first := item.formalFirst) typed locality row (readOnly kind)
    rw [installed]
    refine ⟨⟨kind, rfl, actual⟩, ?_⟩
    intro same selected
    cases selected
    exact ⟨rfl, safe, localOn, fun _ _ => rfl⟩

/-- Append one mixed ordinary completion using its actual finished metadata
and dispatch table. Existing callable bodies stay at their original ordinals. -/
theorem ordinary_prefix_step {p : Prefix} {before after : PackageBindings.Metadata} {old library : RoutineLibrary}
    (count : p.routines.length = before.completed) (next : after.completed = before.completed + 1)
    (available : after.completed ≤ after.routines.length) (tables : CompletedTables before after)
    (states : after.states = before.states) (prior : p.Valid before.stateSchema)
    (stored : p.StoredReads before) (slots : p.PackageSlots before) (agrees : p.RunsIn before.stateSchema old)
    (members : library.effects = ApplicationPackageCalls.completedEnvironment after)
    (typed : library.environment.Typed after.stateSchema) (locality : library.environment.LocalOn library.effects)
    (kept : ∀ id, id ≤ before.completed → library.environment.functions id = old.environment.functions id)
    (readOnly : let item := after.routineAt after.completed; item.kind = .function → (item.effects after).writes = []) :
    let slot := ordinarySlot library after after.completed
    let completed := p.appendRoutine slot
    completed.Valid after.stateSchema ∧ completed.routines.length = after.completed ∧
      completed.StoredReads after ∧ completed.PackageSlots after ∧ completed.RunsIn after.stateSchema library := by
  let slot := ordinarySlot library after after.completed
  have successor : p.routines.length + 1 = after.completed := by omega
  have positive : 0 < after.completed := by omega
  obtain ⟨actual, every⟩ := ordinary_slot_facts members typed locality positive (Nat.le_refl _) available readOnly
  have schema := ApplicationPackageRoutineSources.state_schema_equal states
  refine ⟨Prefix.appendRoutine_valid (schema ▸ prior) (fun f chosen => (every f chosen).2.1)
    (fun f chosen => (every f chosen).2.2.1), ?_, ?_, ?_, ?_⟩
  · simpa only [Prefix.appendRoutine, List.length_append, List.length_singleton] using successor
  · apply (stored.transfer count states tables).append
    intro f chosen
    rw [successor]
    exact (every f chosen).1
  · exact (slots.transfer count tables).append (successor.symm ▸ actual)
  · apply Prefix.RunsIn.append (schema ▸ agrees) (fun id earlier => kept id (count ▸ earlier))
    intro f chosen frame _ args _
    rw [successor]
    exact (every f chosen).2.2.2 frame args

/-- The expression successor installs its total adapter at exactly one new
identity. The original fitting-frame result suffices for that slot; every
previous dispatch is identical even on raw frames and inputs. -/
theorem Prefix.RunsIn.expression {p : Prefix} {schema : StateSchema} {library : RoutineLibrary}
    {f : PackageFunction} (prior : p.RunsIn schema library)
    (count : library.environment.signatures.length = p.routines.length)
    (result : ∀ frame, schema.Fits frame → ∀ args, ArgumentsFit f.signature.formals args →
      f.run frame args = some ((f.extend schema library).environment.functions (library.environment.signatures.length + 1) frame args)) :
    (p.appendRoutine (some f)).RunsIn schema (f.extend schema library) := by
  apply prior.append
  · intro id earlier
    have apart : id ≠ library.environment.signatures.length + 1 := by omega
    funext frame args
    simp only [PackageFunction.extend, apart, ↓reduceIte]
  · intro same selected
    cases selected
    rw [← count]
    exact result

theorem signatures_length {p : Prefix} {info : PackageBindings.Metadata} {library : RoutineLibrary}
    (locality : library.environment.LocalOn library.effects) (members : library.effects = ApplicationPackageCalls.completedEnvironment info)
    (available : info.completed ≤ info.routines.length) (count : p.routines.length = info.completed) :
    library.environment.signatures.length = p.routines.length := by
  have length : library.environment.signatures.length = library.effects.length := by simp [locality.footprints.1]
  rw [length, members, count]
  simp only [ApplicationPackageCalls.completedEnvironment, List.length_map, List.length_take, Nat.min_eq_left available]

end Silver.ScalarFunctions.ExpressionFunctions
