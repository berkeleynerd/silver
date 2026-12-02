module

public import Silver.ApplicationPackageRecursiveSyntaxUnique
public import Silver.ApplicationPackageRoutineSourceEntries

@[expose] public section

namespace Silver.ScalarExpression

/-- The original syntax requires a nonempty input after trivia. This bounds
its initial cursor even when a caller supplied only the grammar relation. -/
theorem sourceGrammar_unique {text names arrays maskFirst maskAfter allowSign position left right}
    (one : sourceSyntaxAt text names arrays maskFirst maskAfter allowSign position left)
    (two : sourceSyntaxAt text names arrays maskFirst maskAfter allowSign position right) : left = right := by
  have startsInside {Mode : Type} {atom : Precedence.AtomGrammar Mode} {depth mode}
      (reading : Precedence.nestedDepth text atom depth mode allowSign position left) :
      skip text position ≤ text.length := by
    cases depth with
    | zero => cases reading
    | succ _ => exact (Precedence.ExpressionAt.start reading).2
  have inside : skip text position ≤ text.length := by
    cases arrays with
    | nil =>
      obtain ⟨_, reading⟩ := one
      exact startsInside reading
    | cons head tail =>
      obtain ⟨_, reading⟩ := one
      exact startsInside reading
  have within : position ≤ text.length + 1 := by
    apply Nat.le_of_not_gt
    intro beyond
    have positive : position ≠ 0 := by omega
    have exhausted : Cursor.remaining text position = [] := List.drop_eq_nil_of_le (by omega)
    simp [skip, positive, Cursor.triviaPosition, exhausted, Cursor.endPosition, triviaEnd] at inside
    omega
  exact Option.some.inj ((parseWithArrays_complete one (text.length + 2) within (by omega)).symm.trans
    (parseWithArrays_complete two (text.length + 2) within (by omega)))

end Silver.ScalarExpression

namespace Silver.ApplicationPackageBodies
open Compose ApplicationPackageDeclarations

private theorem local_history_same {calls text info routine before rows final before' rows' final'}
    (one : LocalObjects calls text info routine before rows final)
    (two : LocalObjects calls text info routine before' rows' final') (start : before = before') :
    rows = rows' ∧ final = final' := by
  induction one generalizing before' rows' final' with
  | finished atBegin =>
    cases two with
    | finished => exact ⟨rfl, start⟩
    | added beforeBegin _ _ _ _ => rw [← start] at beforeBegin; exact False.elim (atBegin beforeBegin)
  | @added row final following beforeBegin _ parsed _ _ ih =>
    cases two with
    | finished atBegin => rw [← start] at atBegin; exact False.elim (atBegin beforeBegin)
    | @added row' _ _ _ _ parsed' _ rest' =>
      have object := parsed.symm.trans
        ((congrArg (fun state : InitializationFrame => calls.objectAt text state.frame info true) start).trans parsed')
      have same : row = row' := congr (congrArg LocalObject.mk start) object
      cases same
      obtain ⟨suffix, finish⟩ := ih rest' rfl
      exact ⟨congrArg (List.cons _) suffix, finish⟩

theorem LocalObjects.unique {calls text info routine before rows final rows' final'}
    (one : LocalObjects calls text info routine before rows final)
    (two : LocalObjects calls text info routine before rows' final') : rows = rows' ∧ final = final' :=
  local_history_same one two rfl

theorem OutputFrames.unique {calls text info item locals} (one two : OutputFrames calls text info item locals) :
    one = two := by
  rcases one with ⟨initial, final, read, installed⟩
  rcases two with ⟨initial', final', read', installed'⟩
  cases Option.some.inj (read.symm.trans read')
  cases Option.some.inj (installed.symm.trans installed')
  rfl

theorem CompletionFrames.unique {calls text globals info result} (one two : CompletionFrames calls text globals info result) :
    one = two := by
  rcases one with ⟨sig, entry, locals, rows, signed, _, entered, _, declarations, outputs, executed⟩
  rcases two with ⟨sig', entry', locals', rows', signed', _, entered', _, declarations', outputs', executed'⟩
  cases signed.symm.trans signed'
  cases entered.symm.trans entered'
  obtain ⟨sameRows, sameLocals⟩ := declarations.unique declarations'
  cases sameRows
  cases sameLocals
  cases outputs.unique outputs'
  rfl

end Silver.ApplicationPackageBodies

namespace Silver.ApplicationPackageInitializers
open Compose Predicate Packages ApplicationPackageBodies ApplicationPackageDeclarations

private def readOutputRows (calls : CompletionCalls) (text : Source) (info : PackageBindings.Metadata) :
    List Nat → InitializationFrame → Option (List OutputObject × InitializationFrame)
  | [], state => some ([], state)
  | index :: rest, state =>
    if (info.parameterAt index).mode ≠ .output then readOutputRows calls text info rest state
    else do
      let next ← outputInitializer calls text info (info.parameterAt index) state
      let (rows, final) ← readOutputRows calls text info rest next
      return (⟨index, state, next⟩ :: rows, final)

private theorem OutputObjects.readRows {calls text info indices before rows after}
    (source : OutputObjects calls text info indices before rows after) :
    readOutputRows calls text info indices before = some (rows, after) := by
  induction source with
  | nil => rfl
  | skipped input _ ih => simp only [readOutputRows, ite_eq_left input, ih]
  | added output read _ ih => simp [readOutputRows, output, read, ih]

theorem OutputObjects.unique {calls text info indices before rows after rows' after'}
    (one : OutputObjects calls text info indices before rows after)
    (two : OutputObjects calls text info indices before rows' after') : rows = rows' ∧ after = after' := by
  exact Prod.mk.inj (Option.some.inj (one.readRows.symm.trans two.readRows))

theorem LocalValueAt.unique {bound info text frame out left right}
    (one : LocalValueAt bound info text frame out left) (two : LocalValueAt bound info text frame out right) :
    left = right := by
  cases one with
  | integer kind reading =>
    cases two with
    | integer _ other =>
      exact congrArg (scalarInitializer bound info _ out)
        (congrArg ScalarExpression.Parsed.expression (ScalarExpression.sourceGrammar_unique reading other))
    | boolean other _ _ => simp [kind] at other
  | boolean kind reading _ =>
    cases two with
    | integer other _ => simp [kind] at other
    | boolean _ other _ => rw [condition_unique reading other]

theorem LocalValuesAt.unique {bound info text rows left right} (one : LocalValuesAt bound info text rows left)
    (two : LocalValuesAt bound info text rows right) : left = right := by
  induction one generalizing right with
  | nil => cases two; rfl
  | cons head _ ih =>
    cases two with
    | cons head' rest' => rw [head.unique head', ih rest']

theorem OutputValuesAt.unique {bound calls info text rows left right} (one : OutputValuesAt bound calls info text rows left)
    (two : OutputValuesAt bound calls info text rows right) : left = right := by
  induction one generalizing right with
  | nil => cases two; rfl
  | cons head _ ih =>
    cases two with
    | cons head' rest' => rw [(actual_unique head head').1, ih rest']

end Silver.ApplicationPackageInitializers

namespace Silver.ApplicationPackageRoutineResults
open Compose Predicate Packages ApplicationPackageFrameLayout

private theorem integer_slot {frame : FrameLayout} (unique : frame.Injective) {left right : Nat}
    (same : frame.integers left = frame.integers right) : left = right := by
  have placed : frame.place (.integer left) = frame.place (.integer right) := by
    simp only [FrameLayout.place, same]
  exact ScalarProcedures.Cell.integer.inj (unique placed)

private theorem boolean_slot {frame : FrameLayout} (unique : frame.Injective) {left right : Nat}
    (same : frame.booleans left = frame.booleans right) : left = right := by
  have placed : frame.place (.boolean left) = frame.place (.boolean right) := by
    simp only [FrameLayout.place, same]
  exact ScalarProcedures.Cell.boolean.inj (unique placed)

/-- Implicit copy-back identifies a formal by its source row. In the original
routine layout two active slots carrying that row must coincide. -/
theorem FormalResultAt.unique {context formal left right bound info}
    (one : FormalResultAt context formal left) (two : FormalResultAt context formal right)
    (unique : (layout bound info context).Injective) : left = right := by
  cases one with
  | @integer first kind positive active row =>
    cases two with
    | boolean wrong _ _ _ => simp [kind] at wrong
    | @integer second _ positive' active' row' =>
      have same : (scalarRows context).getD (first - 1) {} = (scalarRows context).getD (second - 1) {} := by
        rw [scalarRows_get context first, scalarRows_get context second, row, row']
      have fixed := live_address_stable bound info .integer (scalarRows context) (scalarRows context) first second
        ⟨positive, by simpa only [scalarRows, List.length_map] using active⟩
        ⟨positive', by simpa only [scalarRows, List.length_map] using active'⟩ same
      rw [integer_slot unique fixed]
  | @boolean first kind positive active row =>
    cases two with
    | integer wrong _ _ _ => simp [kind] at wrong
    | @boolean second _ positive' active' row' =>
      have same : (booleanRows context).getD (first - 1) {} = (booleanRows context).getD (second - 1) {} := by
        rw [booleanRows_get context first, booleanRows_get context second, row, row']
      have fixed := live_address_stable bound info .boolean (booleanRows context) (booleanRows context) first second
        ⟨positive, by simpa only [booleanRows, List.length_map] using active⟩
        ⟨positive', by simpa only [booleanRows, List.length_map] using active'⟩ same
      rw [boolean_slot unique fixed]

theorem ProcedureResultsAt.unique {context formals left right bound info}
    (one : ProcedureResultsAt context formals left) (two : ProcedureResultsAt context formals right)
    (unique : (layout bound info context).Injective) : left = right := by
  induction one generalizing right with
  | nil => cases two; rfl
  | input mode _ ih =>
    cases two with
    | input _ rest' => exact ih rest'
    | output wrong _ _ => exact False.elim (wrong mode)
  | output mode head _ ih =>
    cases two with
    | input wrong _ => exact False.elim (mode wrong)
    | output _ head' rest' => rw [head.unique head' unique, ih rest']

end Silver.ApplicationPackageRoutineResults

namespace Silver.ApplicationPackageRoutineSources
open Compose Predicate Packages ApplicationPackageBodies ApplicationPackageDeclarations
open ApplicationPackageFrameLayout ApplicationPackageInitializers ApplicationPackageRoutineResults

theorem ResultValuesAt.unique {text context info item scan left right bound}
    (one : ResultValuesAt text context info item scan left) (two : ResultValuesAt text context info item scan right)
    (unique : (layout bound info context).Injective) : left = right := by
  cases one with
  | function kind reading =>
    cases two with
    | function _ other => rw [(actual_unique reading other).1]
    | procedure wrong _ => simp [kind] at wrong
  | procedure kind reading =>
    cases two with
    | function wrong _ => simp [kind] at wrong
    | procedure _ other => exact reading.unique other unique

theorem RoutineCode.unique {reader calls text globals info result readers}
    {frames : CompletionFrames (declarationReaders reader calls) text globals info result}
    (one two : RoutineCode frames readers)
    (layoutUnique : (layout text.length frames.signature.info frames.bodySource.context).Injective) : one = two := by
  rcases one with ⟨locals, rows, outputs, body, results, localSource, history, outputSource, bodySource, resultSource⟩
  rcases two with ⟨locals', rows', outputs', body', results', localSource', history', outputSource', bodySource', resultSource'⟩
  cases localSource.unique localSource'
  cases (history.unique history').1
  cases outputSource.unique outputSource'
  cases bodySource.unique bodySource'
  cases resultSource.unique resultSource' layoutUnique
  rfl

/-- All source entries agree for the original completion history. The
per-row layout is supplied directly by the admission parser's BodyHistory. -/
theorem RoutineEntriesAt.unique {reader calls text readers specRows rows left}
    (one : RoutineEntriesAt reader calls text readers specRows rows left) :
    ∀ {right}, RoutineEntriesAt reader calls text readers specRows rows right →
      (∀ row ∈ rows, row.SourceLayout reader calls text) → left = right := by
  induction one with
  | nil => intro right two _; cases two; rfl
  | @cons row rows entries frames code _ _ _ ih =>
    intro right two layouts
    cases two with
    | cons frames' code' _ _ suffix =>
      cases frames.unique frames'
      obtain ⟨original, frame⟩ := layouts row List.mem_cons_self
      cases frames.unique original
      cases code.unique code' frame.unique
      rw [ih suffix (fun seen member => layouts seen (List.mem_cons_of_mem _ member))]

end Silver.ApplicationPackageRoutineSources
