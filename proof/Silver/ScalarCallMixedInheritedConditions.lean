module

public import Silver.ScalarCallMixedClassification
public import Silver.PredicateNativeProgress

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate

/-- Reuse the String, Character, length and ordinary Boolean productions where
the typed source classifier selects them. The two stages stop at different
cursors and never consume a following Boolean chain. -/
inductive ConditionStage | primary | relation

def ConditionStage.read (stage : ConditionStage) (text : Source) (ctx : ParseContext) (facts : ActiveFlow) (p : Nat) : ConditionResult :=
  match stage with
  | .primary => readPrimary text ctx p facts
  | .relation => readRelation text ctx p facts

def ConditionStage.Source (stage : ConditionStage) (text : Silver.Source) (ctx : ParseContext) (facts : ActiveFlow)
    (p : Nat) (c : Condition) (result : ConditionResult) : Prop :=
  match stage with
  | .primary => Predicate.PrimaryAt text ctx p facts c result
  | .relation => Predicate.RelationAt text ctx p facts c result

theorem ConditionStage.recover (stage : ConditionStage) {text ctx facts p}
    (tv : Compose.Expressions.ValidText text) (nv : Compose.Expressions.ValidNames text ctx.names)
    (bounded : p ≤ text.length + 1) (success : (stage.read text ctx facts p).after ≠ 0) :
    (∃ c, stage.Source text ctx facts p c (stage.read text ctx facts p)) ∧
      p < (stage.read text ctx facts p).after ∧ (stage.read text ctx facts p).after ≤ text.length + 1 := by
  cases stage with
  | primary =>
    have factsAt := primary_sound text ctx p facts tv nv bounded success
    exact ⟨factsAt.1, Native.primary_progress text ctx p facts tv nv bounded success, factsAt.2⟩
  | relation =>
    have factsAt := relation_sound text ctx p facts tv nv bounded success
    exact ⟨factsAt.1, Native.relation_progress text ctx p facts tv nv bounded success, factsAt.2⟩

theorem ConditionStage.complete (stage : ConditionStage) {text ctx facts p c result}
    (source : stage.Source text ctx facts p c result) : stage.read text ctx facts p = result := by
  cases stage with
  | primary => exact primary_complete source
  | relation => exact relation_complete source

theorem ConditionStage.unique (stage : ConditionStage) {text ctx facts p a b r s}
    (one : stage.Source text ctx facts p a r) (two : stage.Source text ctx facts p b s) : a = b := by
  cases stage with
  | primary => exact primary_unique one two
  | relation => exact relation_unique one two

def inheritedCondition (after : Nat) (c : Condition) : Parsed BooleanOperand := ⟨after, ⟨.existing c, []⟩⟩

noncomputable def inheritedConditions (stage : ConditionStage) (text : Source) (ctx : ParseContext) (facts : ActiveFlow)
    (tv : Compose.Expressions.ValidText text) (nv : Compose.Expressions.ValidNames text ctx.names) : Grammar text BooleanOperand where
  read := fun p =>
    if good : p ≤ text.length + 1 ∧ (stage.read text ctx facts p).after ≠ 0 then
      some (inheritedCondition (stage.read text ctx facts p).after (stage.recover tv nv good.1 good.2).1.choose)
    else none
  At := fun p v => ∃ c result, stage.Source text ctx facts p c result ∧ result.after ≠ 0 ∧ inheritedCondition result.after c = v
  recognizes := by
    intro p v bounded
    constructor
    · intro found
      split at found
      · rename_i good
        cases found
        exact ⟨_, _, (stage.recover tv nv good.1 good.2).1.choose_spec, good.2, rfl⟩
      · contradiction
    · rintro ⟨c, result, source, success, rfl⟩
      have same := stage.complete source
      have good : p ≤ text.length + 1 ∧ (stage.read text ctx facts p).after ≠ 0 := ⟨bounded, same ▸ success⟩
      split
      · rename_i reached
        rw [stage.unique (stage.recover tv nv reached.1 reached.2).1.choose_spec source, same]
      · contradiction
  bounds := by
    rintro p v bounded ⟨c, result, source, success, rfl⟩
    have same := stage.complete source
    have extent := (stage.recover tv nv bounded (same ▸ success)).2
    exact same ▸ extent

theorem inheritedConditions_original {file : OriginalFile} {ctx : ParseContext} {facts : ActiveFlow}
    {tv : Compose.Expressions.ValidText file.prefixBytes} {nv : Compose.Expressions.ValidNames file.prefixBytes ctx.names}
    (normal : Compose.NamesNormal ctx.names) (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (arrays : ctx.ArraysReady file.prefixBytes) (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (path : facts.path.Bounded) (stage : ConditionStage) :
    (inheritedConditions stage file.prefixBytes ctx facts tv nv).Original (callerAt ctx) ExpressionActual.boolean := by
  rintro p value _ _ ⟨term, result, source, _, rfl⟩
  apply PayloadFacts.atom rfl
  apply inherited_condition_readable ctx term
  cases stage with
  | primary => exact (primary_valid normal nv base arrays compatible path source).1.readable
  | relation => exact (relation_valid normal nv base arrays compatible path source).1.readable

end Silver.ScalarFunctions.Occurrence.Mixed
