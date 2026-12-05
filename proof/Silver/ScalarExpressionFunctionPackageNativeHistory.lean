module

public import Silver.ScalarExpressionFunctionPackageNativeContracts

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageNative
open Compose Compose.Expressions Predicate Packages Occurrence ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageCalls (completedEnvironment)

/-- Replace precisely the completion call in the original package-unit loop.
The object phase and footer retain the caller's original selection. -/
def unitCalls (base : UnitCalls) (expression : RunExpression) (routines : OrdinaryCalls) : UnitCalls :=
  {base with completionAt := run expression routines}

/-- At each original source ordinal, both views have the same number of
completed routines, original interfaces and accumulated native effect rows. -/
structure HistoryPrefix (initial current : PackageBindings.Metadata) (rows : List RoutineRead) : Prop where
  count : current.completed = initial.completed + rows.length
  states : current.states = initial.states
  routines : current.routines.map routineDeclaration = initial.routines.map routineDeclaration
  formals : current.parameters.map formalDeclaration = initial.parameters.map formalDeclaration
  effects : completedEnvironment current = completedEnvironment initial ++ rows.map RoutineRead.effectEntry

private theorem HistoryPrefix.empty (info : PackageBindings.Metadata) : HistoryPrefix info info [] :=
  ⟨rfl, rfl, rfl, rfl, by simp⟩

private theorem HistoryPrefix.cons {row : RoutineRead} {later : List RoutineRead} {final : PackageBindings.Metadata}
    (add : row.result.info.completed = row.before.info.completed + 1)
    (states : row.result.info.states = row.before.info.states) (tables : CompletedTables row.before.info row.result.info)
    (summary : completedEnvironment row.result.info = completedEnvironment row.before.info ++ [row.effectEntry])
    (tail : HistoryPrefix row.result.info final later) : HistoryPrefix row.before.info final (row :: later) := by
  refine ⟨?_, tail.states.trans states, tail.routines.trans tables.routineDeclarations,
    tail.formals.trans tables.declared, ?_⟩
  · rw [tail.count, add, List.length_cons]
    omega
  · simpa only [summary, List.map_cons, List.append_assoc, List.singleton_append] using tail.effects

/-- The original unit execution selects every completion in source order,
including ordinary and expression forms. Earlier rows, signatures, formals,
private states, and summaries are reconstructed at each current cursor. -/
theorem source_history {base expression routines text before rows result}
    (history : RoutineHistory (unitCalls base expression routines) text before rows result) :
    HistoryPrefix before.info result.info rows ∧
      ∀ offset row, rows[offset]? = some row →
        HistoryPrefix before.info row.before.info (rows.take offset) ∧
        run expression routines text row.before.globals row.before.info = row.result ∧
        row.before.globals.position < row.result.globals.position := by
  induction history with
  | finished phase allRead footer =>
    dsimp only [unitStep] at footer
    cases footer
    exact ⟨.empty _, by simp⟩
  | @added row later result phase pending read advanced rest ih =>
    have source : run expression routines text row.before.globals row.before.info = row.result := read
    have present : (run expression routines text row.before.globals row.before.info).globals.position ≠ 0 := by
      rw [source]
      exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    obtain ⟨add, _, states, tables, _⟩ := accepted_tables present
    rw [source] at add states tables
    have summary := appended_environment tables states add pending
    refine ⟨HistoryPrefix.cons add states tables summary ih.1, ?_⟩
    intro offset seen found
    cases offset with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at found
      subst seen
      exact ⟨.empty _, source, advanced⟩
    | succ offset =>
      obtain ⟨earlier, reading, moves⟩ := ih.2 offset seen (by simpa only [List.getElem?_cons_succ] using found)
      exact ⟨HistoryPrefix.cons add states tables summary earlier, reading, moves⟩

/-- A row advanced by Package_Body_At supplies the accepted ordinary stages
without a separate successful body parse. -/
theorem ordinary_row {base expression routines text before rows result} {offset : Nat} {row : RoutineRead}
    (history : RoutineHistory (unitCalls base expression routines) text before rows result)
    (atRow : rows[offset]? = some row)
    (ordinary : ¬selected text (packageHeader text row.before.globals row.before.info)) :
    let h := packageHeader text row.before.globals row.before.info
    ∃ arm locals ready returned, enteredLocals routines text h h.catalog {frame := h.frame} = some locals ∧
      installOutputs routines text h h.catalog (begun routines text locals) = some ready ∧
      routines.primitives.validState text ready.frame = true ∧
      checkedReturn routines text h.catalog h (completionContextOf routines.primitives ready (decide (h.item.kind = .procedure))) (bodyScan routines text h h.catalog ready) = some returned ∧
      checkedEnding routines text row.before.globals h returned = some arm ∧ row.result = arm.install h row.before.globals := by
  obtain ⟨_, native, advances⟩ := (source_history history).2 offset row atRow
  have positive : (run expression routines text row.before.globals row.before.info).globals.position ≠ 0 := by
    rw [native]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances)
  simpa only [native] using ordinary_completion ordinary positive

/-- One native result call at the reached expression cursor suffices for the
entire package-unit row. The source position, completed metadata and parse
result are all derived from the actual routine loop and body interpretation. -/
theorem expression_row {base expression routines before rows result} {offset : Nat} {row : RoutineRead} {file : OriginalFile} {p : Prefix}
    (history : RoutineHistory (unitCalls base expression routines) file.prefixBytes before rows result)
    (atRow : rows[offset]? = some row) (original : file.Valid) (valid : ValidText file.prefixBytes)
    (framed : ReaderFrame file.prefixBytes row.before.globals) (typed : row.before.info.Typed)
    (started : file.first ≤ row.before.globals.position)
    (chosen : selected file.prefixBytes (packageHeader file.prefixBytes row.before.globals row.before.info))
    (value : let h := packageHeader file.prefixBytes row.before.globals row.before.info
      expression file.prefixBytes h.context h.frame.position (mark h) h.catalog =
        NativeBody.runPackageBody h file p valid (packageHeader_frame valid framed typed)) :
    readMatchedPackageCompletion file row.before.globals row.before.info p valid framed typed = some row.result := by
  obtain ⟨_, native, advances⟩ := (source_history history).2 offset row atRow
  have positive : row.result.globals.position ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances)
  have present : (run expression routines file.prefixBytes row.before.globals row.before.info).globals.position ≠ 0 := native.symm ▸ positive
  have equation := matched_dispatch (ordinary := ordinaryBody routines) original valid framed typed started (selected_eligible chosen present) value
  rw [← run_dispatch, native] at equation
  cases parsed : readMatchedPackageCompletion file row.before.globals row.before.info p valid framed typed with
  | none =>
    rw [parsed] at equation
    exact False.elim (positive (congrArg (fun (out : CompletionResult) => out.globals.position) equation))
  | some out =>
    rw [parsed] at equation
    exact congrArg some equation.symm

end Silver.ScalarFunctions.ExpressionFunctions.PackageNative
