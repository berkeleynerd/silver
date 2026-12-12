module

public import Silver.ProtectedCurrentInventory
public import Silver.ApplicationPackageUnitHistoryUnique
public import Silver.ApplicationPackageSpecificationSyntaxUnique

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose ApplicationPackageDeclarations ApplicationPackageBodies

namespace BodyFrame

theorem Entry.unique {text outer info saved inner saved' inner'}
    (one : Entry text outer info saved inner) (two : Entry text outer info saved' inner') :
    saved = saved' ∧ inner = inner' := by
  obtain ⟨metadata, frame⟩ := Prod.mk.inj ((enter_iff.mpr one).symm.trans (enter_iff.mpr two))
  exact ⟨metadata, Option.some.inj frame⟩

theorem Completions.unique {step text inner info rows result rows' result'}
    (one : Completions step text inner info rows result)
    (two : Completions step text inner info rows' result') : rows = rows' ∧ result = result' := by
  induction one generalizing rows' result' with
  | done _ _ stop =>
    cases two with
    | done => exact ⟨rfl, rfl⟩
    | rejected inside | next inside => omega
  | rejected _ _ inside stalled =>
    cases two with
    | done _ _ stop => omega
    | rejected => exact ⟨rfl, rfl⟩
    | next _ moved => omega
  | next inside moved _ ih =>
    cases two with
    | done _ _ stop => omega
    | rejected _ _ _ stalled => omega
    | next _ _ rest =>
      obtain ⟨rfl, equal⟩ := ih rest
      exact ⟨rfl, equal⟩

end BodyFrame

namespace PackageUnit

theorem SuffixHistory.unique {calls text before result}
    (one two : SuffixHistory calls text before result) : one = two := by
  rcases one with ⟨objects, next, rows, declarations, completions, _⟩
  rcases two with ⟨objects', next', rows', declarations', completions', _⟩
  obtain ⟨rfl, rfl⟩ := declarations.unique declarations'
  cases (completions.unique completions').1
  rfl

theorem History.unique {base expression completion locals result}
    (one two : History base expression completion locals result) : one = two := by
  have first := one.route
  have second := two.route
  dsimp only at first second
  have equal : one.before = two.before := by
    rcases first with ⟨absent, before⟩ | ⟨present, _, before⟩
    · rcases second with ⟨_, another⟩ | ⟨present, _⟩
      · exact before.trans another.symm
      · exact False.elim (present absent)
    · rcases second with ⟨absent, _⟩ | ⟨_, _, another⟩
      · exact False.elim (present absent)
      · exact before.trans another.symm
  rcases one with ⟨before, route, suffix, _⟩
  rcases two with ⟨before', route', suffix', _⟩
  cases equal
  cases suffix.unique suffix'
  rfl

end PackageUnit

namespace Specification
open ApplicationPackageNames ApplicationPackageInitializers

private theorem ordinary_not_protected {reader text before after}
    (step : packageStep reader text before = .next after)
    (ordinary : specificationStep (modelSpecificationCalls reader) text before = .next after) :
    packageWord text before.exports.position "protected" = 0 := by
  by_cases selected : packageWord text before.exports.position "protected" = 0
  · exact selected
  apply False.elim
  obtain ⟨_, accepted, metadata⟩ := CellHistory.protected_next selected step
  have absent : before.info.protectedObject = {} := by
    by_cases present : before.info.protectedObject = {}
    · exact present
    apply False.elim
    rw [CellHistory.declaration_rejects_owned reader text before.exports before.info present] at accepted
    exact accepted rfl
  have retained := (CellHistory.ordinary reader text before).1
  rw [ordinary] at retained
  have same : after.info.protectedObject = before.info.protectedObject := congrArg CellHistory.Fields.owner retained
  have present := ((read_post reader text before.exports before.info).2.2 accepted).2.2.2.1
  exact present ((congrArg PackageBindings.Metadata.protectedObject metadata).symm.trans (same.trans absent))

private theorem exportHistory_same {reader text before rows last before' rows' last'}
    (one : ExportHistory reader text before rows last)
    (two : ExportHistory reader text before' rows' last') (start : before = before') :
    rows = rows' ∧ last = last' := by
  induction one generalizing before' rows' last' with
  | ready step =>
    cases two with
    | ready => exact ⟨rfl, start⟩
    | ordinary step' _ _ _ | privateObject _ step' _ =>
      rw [← start] at step'
      cases step.symm.trans step'
  | @ordinary row rows last step original source _ ih =>
    cases two with
    | ready step' => rw [← start] at step'; cases step.symm.trans step'
    | privateObject selected step' _ =>
      rw [← start] at selected
      exact False.elim (selected (ordinary_not_protected step original))
    | @ordinary row' _ _ step' _ source' rest =>
      rw [← start] at step'
      have next := SpecificationStep.next.inj (step.symm.trans step')
      rw [← start, ← next] at source'
      have same : row = row' := congr (congr (congrArg SpecificationItem.mk start) next)
        (SpecificationSyntax.SourceAt.unique source source')
      obtain ⟨remaining, final⟩ := ih rest next
      exact ⟨by rw [same, remaining], final⟩
  | privateObject selected step _ ih =>
    cases two with
    | ready step' => rw [← start] at step'; cases step.symm.trans step'
    | ordinary step' original _ _ =>
      rw [← start] at step' original
      exact False.elim (selected (ordinary_not_protected step' original))
    | privateObject _ step' rest =>
      rw [← start] at step'
      exact ih rest (SpecificationStep.next.inj (step.symm.trans step'))

theorem ExportHistory.unique {reader text before rows last rows' last'}
    (one : ExportHistory reader text before rows last)
    (two : ExportHistory reader text before rows' last') : rows = rows' ∧ last = last' :=
  exportHistory_same one two rfl

theorem ExportSource.unique {reader text info result} (one two : ExportSource reader text info result) : one = two := by
  rcases one with ⟨first, last, rows, entered, history, _, _⟩
  rcases two with ⟨first', last', rows', entered', history', _, _⟩
  cases SpecificationStart.loop.inj (entered.symm.trans entered')
  obtain ⟨rfl, rfl⟩ := history.unique history'
  rfl

theorem MemberReads.unique {reader text before after after'}
    (one : MemberReads reader text before after) (two : MemberReads reader text before after') : after = after' := by
  induction one generalizing after' with
  | finished step =>
    cases two with
    | finished other => exact Step.finished.inj (step.symm.trans other)
    | next other => cases step.symm.trans other
  | next step _ ih =>
    cases two with
    | finished other => cases step.symm.trans other
    | next other rest =>
      cases Step.next.inj (step.symm.trans other)
      exact ih rest

theorem ComponentReads.unique {reader text before rows result rows' result'}
    (one : ComponentReads reader text before rows result) (two : ComponentReads reader text before rows' result') :
    rows = rows' ∧ result = result' := by
  induction one generalizing rows' result' with
  | rejected step =>
    cases two with
    | rejected other => cases Step.rejected.inj (step.symm.trans other); exact ⟨rfl, rfl⟩
    | finished other | next other => cases step.symm.trans other
  | finished step =>
    cases two with
    | finished other => exact ⟨rfl, Step.finished.inj (step.symm.trans other)⟩
    | rejected other | next other => cases step.symm.trans other
  | next step _ ih =>
    cases two with
    | rejected other | finished other => cases step.symm.trans other
    | next other rest =>
      cases Step.next.inj (step.symm.trans other)
      obtain ⟨rfl, equal⟩ := ih rest
      exact ⟨rfl, equal⟩

theorem DeclarationHistory.unique {reader text frame info result}
    (one two : DeclarationHistory reader text frame info result) : one = two := by
  rcases one with ⟨entry, privatePart, objects, entered, members, components⟩
  rcases two with ⟨entry', privatePart', objects', entered', members', components'⟩
  cases Step.next.inj (entered.symm.trans entered')
  cases members.unique members'
  cases (components.unique components').1
  rfl

private theorem accepted_owner {reader text frame info}
    (accepted : (read reader text frame info).exports.position ≠ 0) : info.protectedObject = {} := by
  by_cases present : info.protectedObject = {}
  · exact present
  apply False.elim
  rw [CellHistory.declaration_rejects_owned reader text frame info present] at accepted
  exact accepted rfl

theorem PackagePrefix.owned {reader text initial last} (path : PackagePrefix reader text initial last) :
    initial.info.protectedObject ≠ {} → last.info.protectedObject ≠ {} := by
  induction path with
  | here => exact fun owned => owned
  | @next state following last step _ ih =>
    intro owned
    have same := CellHistory.owned_step reader text state owned
    rw [step] at same
    apply ih
    intro absent
    exact owned ((congrArg CellHistory.Fields.owner same).symm.trans absent)

private theorem selected_owner {reader text before after}
    (selected : packageWord text before.exports.position "protected" ≠ 0)
    (step : packageStep reader text before = .next after) : after.info.protectedObject ≠ {} := by
  obtain ⟨_, accepted, metadata⟩ := CellHistory.protected_next selected step
  rw [metadata]
  exact ((read_post reader text before.exports before.info).2.2 accepted).2.2.2.1

theorem PackagePrefix.selected_unique {reader text initial before before'}
    (one : PackagePrefix reader text initial before) (two : PackagePrefix reader text initial before') :
    packageWord text before.exports.position "protected" ≠ 0 →
    (read reader text before.exports before.info).exports.position ≠ 0 →
    packageWord text before'.exports.position "protected" ≠ 0 →
    (read reader text before'.exports before'.info).exports.position ≠ 0 → before = before' := by
  induction one generalizing before' with
  | here =>
    intro selected _ _ accepted'
    cases two with
    | here => rfl
    | next step rest =>
      exact False.elim ((rest.owned (selected_owner selected step)) (accepted_owner accepted'))
  | next step _ ih =>
    intro selected accepted selected' accepted'
    cases two with
    | here =>
      exact False.elim ((‹PackagePrefix _ _ _ _›.owned (selected_owner selected' step)) (accepted_owner accepted))
    | next other rest =>
      cases SpecificationStep.next.inj (step.symm.trans other)
      exact ih rest selected accepted selected' accepted'

theorem PrivatePrefix.unique {reader text initial result} (one two : PrivatePrefix reader text initial result) : one = two := by
  have before := one.path.selected_unique two.path one.selected one.accepted two.selected two.accepted
  rcases one with ⟨a, b, path, selected, step, accepted, declaration, preserved⟩
  rcases two with ⟨a', b', path', selected', step', accepted', declaration', preserved'⟩
  cases before
  cases SpecificationStep.next.inj (step.symm.trans step')
  cases declaration.unique declaration'
  rfl

private theorem PrivatePrefix.owned {reader text initial result} (witness : PrivatePrefix reader text initial result) :
    result.info.protectedObject ≠ {} := by
  have present := ((read_post reader text witness.before.exports witness.before.info).2.2 witness.accepted).2.2.2.1
  intro absent
  exact present ((congrArg CellHistory.Fields.owner witness.preserved).symm.trans absent)

theorem PackageOrigin.unique {reader text initial result} (one two : PackageOrigin reader text initial result) : one = two := by
  cases one with
  | ordinary owner empty =>
    cases two with
    | ordinary => rfl
    | declared witness => exact False.elim (witness.owned owner)
  | declared witness =>
    cases two with
    | ordinary owner => exact False.elim (witness.owned owner)
    | declared other => cases witness.unique other; rfl

theorem PackageHistory.unique {reader text info result} (one two : PackageHistory reader text info result) : one = two := by
  rcases one with ⟨entry, entered, _, origin⟩
  rcases two with ⟨entry', entered', _, origin'⟩
  cases SpecificationStart.loop.inj (entered.symm.trans entered')
  cases origin.unique origin'
  rfl

end Specification
end Silver.Packages.ProtectedObjects

namespace Silver.ApplicationAdmission.Current
open Packages.ProtectedObjects

theorem ParsedPackage.unique {reader file length cells base ambient calls sources result}
    (one two : ParsedPackage reader file length cells base ambient calls sources result) : one = two := by
  rcases one with ⟨spec, body, specified, _, _, specificationHistory, _, parsed, _, history, _, _, _⟩
  rcases two with ⟨spec', body', specified', _, _, specificationHistory', _, parsed', _, history', _, _, _⟩
  cases specified.symm.trans specified'
  cases parsed.symm.trans parsed'
  cases specificationHistory.unique specificationHistory'
  cases history.unique history'
  rfl

end Silver.ApplicationAdmission.Current
