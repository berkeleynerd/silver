module

public import Silver.ProtectedOrdinaryBlockSource
public import Silver.ProtectedOrdinaryRoutineSources
public import Silver.ProtectedRoutinePrefixHistory
public import Silver.ApplicationPackageSourceFunctionCalls

@[expose] public section

namespace Silver.Packages.ProtectedObjects.OrdinarySource
open Compose Predicate PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageFrameLayout
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

/-- The signature reader retains the protected boundary. The next ordinal
is therefore ordinary once the incoming completion prefix covers that boundary. -/
theorem header_outside {text : Silver.Source} {globals : ParserState} {info : Metadata}
    (completed : info.protectedRoutineCount ≤ info.completed) :
    (packageHeader text globals info).inAction = false := by
  have kept := congrArg Metadata.protectedRoutineCount (readSignature_exec text globals info true).retains_fields
  have scope : (readSignature text globals info true).info.protectedRoutineCount = info.protectedRoutineCount := by
    simpa only [SignatureStates.unchangedFields] using kept
  change decide (info.completed + 1 ≤ (readSignature text globals info true).info.protectedRoutineCount) = false
  rw [scope]
  exact decide_eq_false (by omega)

/-- Signing the next header changes neither the completed count nor any
earlier row, so each previously available function keeps its empty write mask. -/
theorem header_function_writes {text : Silver.Source} {globals : ParserState} {info : Metadata}
    (known : CompletedFunctionWrites info) :
    CompletedFunctionWrites (packageHeader text globals info).signature.info := by
  have tables := readSignature_tables text globals info
  have kept := congrArg Metadata.completed (readSignature_exec text globals info true).retains_fields
  have count : (readSignature text globals info true).info.completed = info.completed := by
    simpa only [SignatureStates.unchangedFields] using kept
  apply known.of_prefix (Nat.le_of_eq count)
  intro index earlier
  exact (tables.otherRoutines index (by omega)).symm

/-- Read the final restriction at its actual metadata, then transport it
through literal retained routine rows to the earlier completed prefix. -/
theorem retained_function_writes {before after : Metadata}
    (retained : PackageUnit.RetainedPrefix before after) (known : CompletedFunctionWrites after) :
    CompletedFunctionWrites before := by
  intro id positive available function
  have same := retained.rows id positive available
  rw [← same]
  exact known id positive (Nat.le_trans available retained.completed) (same ▸ function)

/-- Each row's incoming metadata is an exact retained prefix of the final
Current result, including the protected counts and every earlier routine. -/
theorem current_routine_prefixes {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result) :
    ∀ row ∈ rows, PackageUnit.RetainedPrefix row.before.info result.info := by
  induction history with
  | finished => simp
  | @added row later result phase pending parsed advanced rest ih =>
    have full : RoutineHistory {base with completionAt := Completion.run expression calls}
        text row.before (row :: later) result := .added phase pending parsed advanced rest
    intro seen member
    rcases List.mem_cons.mp member with rfl | following
    · exact PackageUnit.routine_prefix full
    · exact ih seen following

/-- The actual Current loop advances the ordinal while retaining the
protected boundary, hence every later source header is outside an action. -/
theorem current_routine_outside {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result)
    (initial : before.info.protectedRoutineCount ≤ before.info.completed) :
    ∀ row ∈ rows, (packageHeader text row.before.globals row.before.info).inAction = false := by
  induction history with
  | finished => simp
  | @added row later result phase pending parsed advanced rest ih =>
    change Completion.run expression calls text row.before.globals row.before.info = row.result at parsed
    have live : (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [parsed]
      exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)
    have current := PackageUnit.completion_prefix live
    rw [parsed] at current
    have next : row.after.info.protectedRoutineCount ≤ row.after.info.completed := by
      change row.result.info.protectedRoutineCount ≤ row.result.info.completed
      rw [current.routineScope]
      exact Nat.le_trans initial current.completed
    intro seen member
    rcases List.mem_cons.mp member with rfl | following
    · exact header_outside initial
    · exact ih next seen following

/-- The final full-bundle Complete_Metadata guard supplies every earlier
signed header's function-write restriction. No guard is moved to a shorter source. -/
theorem current_routine_function_writes {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result} {validatorText : Text}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result)
    (complete : completeMetadata validatorText result.info = true) :
    ∀ row ∈ rows, CompletedFunctionWrites (packageHeader text row.before.globals row.before.info).signature.info := by
  intro row member
  exact header_function_writes
    (retained_function_writes (current_routine_prefixes history row member) (completed_function_writes complete))

/-- These are precisely the ordinary-scope and prior-function premises used
by the Current source-to-library fold. Both follow from the actual history. -/
theorem current_routine_metadata {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result} {validatorText : Text}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result)
    (initial : before.info.protectedRoutineCount ≤ before.info.completed)
    (complete : completeMetadata validatorText result.info = true) :
    (∀ row ∈ rows, (packageHeader text row.before.globals row.before.info).inAction = false) ∧
      (∀ row ∈ rows, CompletedFunctionWrites (packageHeader text row.before.globals row.before.info).signature.info) :=
  ⟨current_routine_outside history initial, current_routine_function_writes history complete⟩

theorem current_routine_positive {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result) :
    ∀ row ∈ rows, (Completion.run expression calls text row.before.globals row.before.info).globals.position ≠ 0 := by
  intro row member
  obtain ⟨parsed, _, advanced⟩ := history.readings row member
  change Completion.run expression calls text row.before.globals row.before.info = row.result at parsed
  rw [parsed]
  exact Nat.ne_of_gt (Nat.zero_lt_of_lt advanced)

theorem routine_starts {calls : UnitCalls} {text before rows result first}
    (history : RoutineHistory calls text before rows result) (started : first ≤ before.globals.position) :
    ∀ row ∈ rows, first ≤ row.before.globals.position := by
  induction history with
  | finished => simp
  | @added row later result phase pending parsed advanced rest ih =>
    intro seen member
    rcases List.mem_cons.mp member with rfl | following
    · exact started
    · exact ih (Nat.le_trans started (Nat.le_of_lt advanced)) seen following

/-- The accepted Current reader supplies the actual signed-header source
window at each row's structural frame. -/
theorem current_routine_headers {base : UnitCalls} {expression : RunExpression} {calls : Completion.Calls}
    {specText constants text before rows result}
    (history : RoutineHistory {base with completionAt := Completion.run expression calls} text before rows result)
    (sources : ∀ row ∈ rows,
      ActionSource.RoutineSources specText constants text row.before.globals row.before.info) :
    ∀ row ∈ rows, ActionSource.HeaderSource text row.before.globals row.before.info := by
  intro row member
  exact header_source (sources row member).frame (current_routine_positive history row member)

end Silver.Packages.ProtectedObjects.OrdinarySource
