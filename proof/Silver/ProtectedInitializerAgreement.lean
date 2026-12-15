module

public import Silver.ProtectedCurrentHistoryAgreement
public import Silver.ProtectedPackageInitialValues

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification
open Compose Predicate ApplicationPackageDeclarations ApplicationPackageInitializers

theorem ComponentSyntaxAt.unique {text frame info out left right}
    (one : ComponentSyntaxAt text frame info out left)
    (two : ComponentSyntaxAt text frame info out right) : left = right := by
  rcases left with ⟨ranges, value⟩
  rcases right with ⟨ranges', value'⟩
  obtain ⟨raw, rhs⟩ := one
  obtain ⟨raw', rhs'⟩ := two
  have rangeEq : ranges = ranges' := by
    split at raw
    · rename_i integer
      rw [ite_eq_left integer] at raw'
      exact RangeSyntaxAt.unique raw raw'
    · rename_i other
      rw [ite_eq_right other] at raw'
      exact raw.trans raw'.symm
  exact congr (congrArg ObjectSyntax.mk rangeEq) (ValueSyntax.SourceAt.unique rhs rhs')

theorem ComponentInitializerRow.unique {reader text} (one two : ComponentInitializerRow reader text)
    (before : one.before = two.before) : one = two := by
  rcases one with ⟨state, syntaxTree, _, _, source, _⟩
  rcases two with ⟨state', syntaxTree', _, _, source', _⟩
  cases before
  cases source.unique source'
  rfl

private theorem componentInventory_same {reader text before rows result before' rows' result'}
    (one : ComponentInitializerInventory reader text before rows result)
    (two : ComponentInitializerInventory reader text before' rows' result') (start : before = before') :
    rows = rows' ∧ result = result' := by
  induction one generalizing before' rows' result' with
  | finished step =>
    cases two with
    | finished other =>
      rw [← start] at other
      exact ⟨rfl, Step.finished.inj (step.symm.trans other)⟩
    | next other => rw [← start] at other; cases step.symm.trans other
  | @next row following rows result step _ ih =>
    cases two with
    | finished other => rw [← start] at other; cases step.symm.trans other
    | @next row' following' rows' result' other rest =>
      rw [← start] at other
      have next := Step.next.inj (step.symm.trans other)
      have same := row.unique row' start
      obtain ⟨remaining, final⟩ := ih rest next
      exact ⟨by rw [same, remaining], final⟩

theorem ComponentInitializerInventory.unique {reader text before rows result rows' result'}
    (one : ComponentInitializerInventory reader text before rows result)
    (two : ComponentInitializerInventory reader text before rows' result') : rows = rows' ∧ result = result' :=
  componentInventory_same one two rfl

private theorem PrivatePrefix.nonempty {reader text initial result} (witness : PrivatePrefix reader text initial result) :
    result.info.states ≠ [] := by
  have positive := ((read_post reader text witness.before.exports witness.before.info).2.2 witness.accepted).2.2.2.2.1
  have same := congrArg CellHistory.Fields.states witness.preserved
  change result.info.states = (read reader text witness.before.exports witness.before.info).info.states at same
  intro empty
  rw [← same, empty] at positive
  contradiction

/-- The component scope and rows are source-determined even when the ordered
value witnesses were independently constructed for different ambient stores. -/
theorem ComponentInitialLocation.rows_unique {reader text info result}
    {source : ExportSource reader text info result} {strings input valid strings' input' valid' values rows values' rows'}
    (one : ComponentInitialLocation source strings input valid values rows)
    (two : ComponentInitialLocation source strings' input' valid' values' rows') :
    rows.map OriginalComponentInitializer.row = rows'.map OriginalComponentInitializer.row := by
  cases one with
  | ordinary empty =>
    cases two with
    | ordinary => rfl
    | declared witness => exact False.elim (witness.nonempty empty)
  | declared witness publicReadings prefixSource prefixFit members components ordered objects =>
    cases two with
    | ordinary empty => exact False.elim (witness.nonempty empty)
    | declared witness' publicReadings' prefixSource' prefixFit' members' components' ordered' objects' =>
      cases witness.unique witness'
      exact ordered.trans ((components.unique components').1.trans ordered'.symm)

theorem InitialValues.componentChecks_unique {reader text info result source strings input valid strings' input' valid'}
    (one : @InitialValues reader text info result source strings input valid)
    (two : @InitialValues reader text info result source strings' input' valid') :
    one.componentChecks = two.componentChecks := by
  have same := one.componentSource.rows_unique two.componentSource
  have checks := congrArg (fun rows : List (ComponentInitializerRow reader text) =>
    (rows.flatMap ComponentInitializerRow.obligations).map Predicate.Check.path) same
  simpa only [InitialValues.componentChecks, List.flatMap_map, Function.comp_def] using checks

end Silver.Packages.ProtectedObjects.Specification
