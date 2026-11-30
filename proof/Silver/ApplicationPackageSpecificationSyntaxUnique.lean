module

public import Silver.ApplicationPackageRoutineSyntaxUnique
public import Silver.ApplicationPackageSpecificationSeedRows

@[expose] public section

namespace Silver.ApplicationPackageInitializers
open Compose ApplicationPackageDeclarations

private theorem arrayExpression_unique {text names arrays position stop stop' expr expr'}
    (one : ScalarExpression.ArrayGrammar.SourceAt text names arrays 0 0 .allElements true position ⟨stop, expr⟩)
    (two : ScalarExpression.ArrayGrammar.SourceAt text names arrays 0 0 .allElements true position ⟨stop', expr'⟩)
    (bounded : position ≤ text.length + 1) : expr = expr' :=
  congrArg ScalarExpression.Parsed.expression (Option.some.inj ((one.canonical bounded).symm.trans (two.canonical bounded)))

theorem RangeSyntaxAt.unique {text names position base result result' left right}
    (one : RangeSyntaxAt text names position base result left) (two : RangeSyntaxAt text names position base result' right) :
    left = right := by
  cases one with
  | absent missing =>
    cases two with
    | absent => rfl
    | present start _ _ _ _ _ => exact (start missing).elim
  | present start lowRead lowSource _ _ highSource =>
    cases two with
    | absent missing => exact (start missing).elim
    | present _ lowRead' lowSource' _ _ highSource' =>
      cases lowRead.symm.trans lowRead'
      rw [arrayExpression_unique lowSource lowSource' (fixedAfter_result_bound text _ "range" true (by decide)),
        arrayExpression_unique highSource highSource' (fixedAfter_result_bound text _ ".." false (by decide))]

theorem SubtypeSyntax.SourceAt.unique {text state left right}
    (one : SubtypeSyntax.SourceAt text state left) (two : SubtypeSyntax.SourceAt text state right) :
    left = right := by
  rcases left with ⟨low, high, lower, upper⟩
  rcases right with ⟨low', high', lower', upper'⟩
  obtain ⟨lowRead, lowSource, highRead, highSource⟩ := one
  obtain ⟨lowRead', lowSource', highRead', highSource'⟩ := two
  cases lowRead.symm.trans lowRead'
  cases highRead.symm.trans highRead'
  dsimp only at lowSource lowSource' highSource highSource'
  rw [arrayExpression_unique lowSource lowSource' (fixedAfter_result_bound text _ "range" true (by decide)),
    arrayExpression_unique highSource highSource' (fixedAfter_result_bound text _ ".." false (by decide))]

theorem ValueSyntax.SourceAt.unique {text base first last out left right}
    (one : ValueSyntax.SourceAt text base first last out left) (two : ValueSyntax.SourceAt text base first last out right) :
    left = right := by
  cases left with
  | integer expr =>
    cases right with
    | integer expr' =>
      exact congrArg ValueSyntax.integer (congrArg ScalarExpression.Parsed.expression
        (ScalarExpression.sourceGrammar_unique one.2 two.2))
    | boolean _ => cases one.1.symm.trans two.1
  | boolean predicate =>
    cases right with
    | integer _ => cases one.1.symm.trans two.1
    | boolean predicate' =>
      obtain ⟨_, reading, _⟩ := one.2
      obtain ⟨_, reading', _⟩ := two.2
      exact congrArg ValueSyntax.boolean (Predicate.condition_unique reading reading')

theorem ObjectSyntax.SourceAt.unique {text frame info localObject out left right}
    (one : ObjectSyntax.SourceAt text frame info localObject out left)
    (two : ObjectSyntax.SourceAt text frame info localObject out right) : left = right := by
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

private def SpecificationSyntax.exportKinds : SpecificationSyntax → List PackageBindings.ExportKind
  | .routine => []
  | .subtype _ => [.integerSubtype]
  | .object out _ => [if out.mark.kind = .integer then .integerConstant else .booleanConstant]

private theorem append_exportKinds {calls text before next item after}
    (step : appendExport calls text before next item = .next after) :
    after.info.exports.map PackageBindings.ExportDeclaration.kind =
      before.info.exports.map PackageBindings.ExportDeclaration.kind ++ [item.kind] := by
  unfold appendExport at step
  rw [(continue_specification_next step).1]
  change (before.info.exports ++ [item]).map PackageBindings.ExportDeclaration.kind = _
  exact List.map_append

/-- A routine leaves the export table intact. Subtypes and objects append
different export kinds, so even independent witnesses of the inner readers
identify their branch from the native continuation's actual output. -/
private theorem SpecificationSyntax.export_kinds {reader text before after inventory}
    (source : SpecificationSyntax.SourceAt reader text before after inventory) :
    after.info.exports.map PackageBindings.ExportDeclaration.kind =
      before.info.exports.map PackageBindings.ExportDeclaration.kind ++ inventory.exportKinds := by
  cases inventory with
  | routine =>
    change specificationRoutine (modelSpecificationCalls reader) text before = .next after at source
    dsimp only [specificationRoutine] at source
    split at source
    · contradiction
    · rw [(continue_specification_next source).1]
      have kept := congrArg PackageBindings.Metadata.exports
        (readSignature_exec text before.exports before.info false).retains_fields
      simp only [SignatureStates.unchangedFields] at kept
      simpa only [modelSpecificationCalls, SpecificationSyntax.exportKinds, List.append_nil] using
        congrArg (List.map PackageBindings.ExportDeclaration.kind) kept
  | subtype inventory =>
    have step := source.1
    dsimp only [specificationSubtype] at step
    split at step
    · contradiction
    · split at step
      · contradiction
      · exact append_exportKinds step
  | object out inventory =>
    obtain ⟨step, parsed, _⟩ := source
    subst out
    dsimp only [specificationObject] at step
    split at step
    · contradiction
    · exact append_exportKinds step

theorem SpecificationSyntax.SourceAt.unique {reader text before after left right}
    (one : SpecificationSyntax.SourceAt reader text before after left)
    (two : SpecificationSyntax.SourceAt reader text before after right) : left = right := by
  have kinds := List.append_cancel_left ((SpecificationSyntax.export_kinds one).symm.trans (SpecificationSyntax.export_kinds two))
  cases left with
  | routine =>
    cases right with
    | routine => rfl
    | subtype _ | object _ _ => cases kinds
  | subtype inventory =>
    cases right with
    | routine => cases kinds
    | subtype inventory' => exact congrArg SpecificationSyntax.subtype (SubtypeSyntax.SourceAt.unique one.2 two.2)
    | object out _ => cases kind : out.mark.kind <;> simp [SpecificationSyntax.exportKinds, kind] at kinds
  | object out inventory =>
    cases right with
    | routine => cases kinds
    | subtype _ => cases kind : out.mark.kind <;> simp [SpecificationSyntax.exportKinds, kind] at kinds
    | object out' inventory' =>
      cases one.2.1.symm.trans two.2.1
      exact congrArg (SpecificationSyntax.object out) (ObjectSyntax.SourceAt.unique one.2.2 two.2.2)

private theorem specificationInventories_same {reader text before rows exit before' rows' exit'}
    (one : SpecificationInventories reader text before rows exit)
    (two : SpecificationInventories reader text before' rows' exit') (start : before = before') :
    rows = rows' ∧ exit = exit' := by
  induction one generalizing before' rows' exit' with
  | returned step =>
    cases two with
    | returned step' =>
      rw [← start] at step'
      exact ⟨rfl, congrArg SpecificationExit.returned (SpecificationStep.returned.inj (step.symm.trans step'))⟩
    | ready step' | next step' _ _ => rw [← start] at step'; cases step.symm.trans step'
  | ready step =>
    cases two with
    | ready step' =>
      rw [← start] at step'
      exact ⟨rfl, congrArg SpecificationExit.ready (SpecificationStep.ready.inj (step.symm.trans step'))⟩
    | returned step' | next step' _ _ => rw [← start] at step'; cases step.symm.trans step'
  | @next row _ _ step source _ ih =>
    cases two with
    | returned step' | ready step' => rw [← start] at step'; cases step.symm.trans step'
    | @next row' _ _ step' source' rest' =>
      rw [← start] at step'
      have next := SpecificationStep.next.inj (step.symm.trans step')
      rw [← start, ← next] at source'
      have same : row = row' :=
        congr (congr (congrArg SpecificationItem.mk start) next) (SpecificationSyntax.SourceAt.unique source source')
      obtain ⟨suffix, finish⟩ := ih rest' next
      exact ⟨by rw [same, suffix], finish⟩

theorem SpecificationInventories.unique {reader text before rows exit rows' exit'}
    (one : SpecificationInventories reader text before rows exit)
    (two : SpecificationInventories reader text before rows' exit') : rows = rows' ∧ exit = exit' :=
  specificationInventories_same one two rfl

end Silver.ApplicationPackageInitializers
