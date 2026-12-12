module

public import Silver.ProtectedCompletion
public import Silver.ProtectedPackageUnit

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Completion
open Compose PackageBindings ApplicationPackageBodies ApplicationPackageDeclarations
open ScalarFunctions.ExpressionFunctions ScalarFunctions.ExpressionFunctions.PackageNative

theorem protected_header {text : Source} {frame : ParserState} {info : Metadata}
    (inside : info.completed < info.protectedRoutineCount) :
    (packageHeader text frame info).inAction = true := by
  have retained := congrArg Metadata.protectedRoutineCount (readSignature_exec text frame info true).retains_fields
  simp only [SignatureStates.unchangedFields] at retained
  change decide (info.completed + 1 ≤ (ApplicationPackageDeclarations.readSignature text frame info true).info.protectedRoutineCount) = true
  rw [retained]
  exact decide_eq_true (by omega)

/-- Each row in an accepted protected body is its own original completion.
The row retains the incoming private frame, all initializer/prefix states,
the statement and return readings, and the exact installed successor. -/
structure Operation (expression : RunExpression) (c : Calls) (text : Source)
    (row : BodyFrame.OperationRow) : Prop where
  selected : row.result = run expression c text row.before row.info
  progress : row.before.position < row.result.globals.position
  locked : (packageHeader text row.before row.info).inAction = true
  block : ¬PackageNative.selected text (packageHeader text row.before row.info)
  source : let h := packageHeader text row.before row.info
    ∃ result locals ready returned,
      enteredLocals c.ordinary text h h.catalog {frame := h.frame} = some locals ∧
      installOutputs c text h h.catalog (begun c.ordinary text locals) = some ready ∧
      c.ordinary.primitives.validState text ready.frame = true ∧
      checkedReturn c text h (context c h ready) (bodyScan c text h ready) = some returned ∧
      checkedEnding c text row.before h returned = some result ∧
      row.result = result.install h row.before ∧
      (input c h ready).allowProcedureCalls = false

theorem operation_of_row {expression c text row}
    (inside : row.info.completed < row.info.protectedRoutineCount)
    (selected : row.result = (step expression c).read text row.before row.info)
    (progress : row.before.position < row.result.globals.position) : Operation expression c text row := by
  change row.result = run expression c text row.before row.info at selected
  have locked := protected_header (text := text) (frame := row.before) inside
  have live : (run expression c text row.before row.info).globals.position ≠ 0 := by
    rw [← selected]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) progress)
  obtain ⟨block, result, ordinary, installed⟩ := action_block locked live
  obtain ⟨locals, ready, returned, localRead, outputRead, valid, returnRead, ending⟩ := ordinary_source ordinary
  refine ⟨selected, progress, locked, block, result, locals, ready, returned,
    localRead, outputRead, valid, returnRead, ending, selected.trans installed, ?_⟩
  simp only [input, PackageHeader.allowsEffects, locked, Bool.not_true, Bool.and_false]

theorem original_operations {expression c text outer info result}
    (source : BodyFrame.BodyRead (step expression c) text outer info result) :
    ∃ saved inner rows ended,
      BodyFrame.Entry text outer info saved inner ∧
      BodyFrame.Completions (step expression c) text inner saved rows ended ∧
      ended.globals.position ≠ 0 ∧ rows.length = info.protectedRoutineCount ∧
      (∀ row ∈ rows, Operation expression c text row) ∧
      result.info = {ended.info with protectedBodyEnd := BodyFrame.footerName text ended.globals.position} ∧
      result.globals = {outer with position := tokenAfter text (BodyFrame.footerName text ended.globals.position).after (.symbol ";")} := by
  obtain ⟨saved, inner, rows, ended, entry, history, live, _, count, _, metadata, _, frame⟩ := source.source
  have zero : saved.completed = 0 := entry.name ▸ entry.empty
  have members := (history.accepted live (by omega)).2.2
  refine ⟨saved, inner, rows, ended, entry, history, live, count, ?_, metadata, frame⟩
  intro row member
  obtain ⟨inside, selected, progress, _⟩ := members row member
  exact operation_of_row inside selected progress

end Silver.Packages.ProtectedObjects.Completion
