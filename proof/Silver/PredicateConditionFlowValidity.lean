module

public import Silver.PredicateConditionFlow
public import Silver.PredicateFlowBounds

@[expose] public section

namespace Silver.Predicate
open Compose

namespace ScalarMetadata

/-- Valid_Flow requires a nonempty current value for writable cells and for
immutable declaration snapshots with positive interval width. A captured
lexical index retains the native allowance for an empty range. -/
def NonemptySlot (names : ScalarExpression.Environment) (declarations index : Nat) : Prop :=
  ScalarExpression.mutability names index = true ∨ index ≤ declarations ∧
    (ScalarExpression.binding names index).bounds.lower < (ScalarExpression.binding names index).bounds.upper

structure FlowReady (names : ScalarExpression.Environment) (declarations : Nat)
    (flow : ActiveFlow) : Prop where
  compatible : OverlayCompatible names declarations flow
  bounded : flow.model.scalars.Bounded
  contained : flow.model.scalars.Refines (flowBounds names)
  nonempty : ∀ index bounds, NonemptySlot names declarations index →
    flow.model.scalars index = some bounds → bounds.isEmpty = false

theorem FlowReady.mutableNonempty {names declarations flow} (ready : FlowReady names declarations flow)
    (index bounds) (mutable : ScalarExpression.mutability names index = true) :
    flow.model.scalars index = some bounds → bounds.isEmpty = false :=
  ready.nonempty index bounds (.inl mutable)

theorem FlowReady.withPath {names declarations flow} (ready : FlowReady names declarations flow)
    (path : PathFacts.Context) : FlowReady names declarations {flow with path := path} :=
  ⟨⟨ready.compatible.count, ready.compatible.immutable⟩,
    ready.bounded, ready.contained, ready.nonempty⟩

theorem FlowReady.refine {names declarations flow} (ready : FlowReady names declarations flow)
    (target : Nat) (operator : Integer.Comparison) (threshold : Int) (truth : Bool)
    (allowed : target = 0 ∨ readsFlowBounds (ScalarExpression.binding names target) target declarations = true) :
    FlowReady names declarations (flow.refine target operator threshold truth) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply overlayCompatible_of_preserved ready.compatible
      ((ActiveFlow.refine_count ..).trans ready.compatible.count)
    intro index positive bounded mutable declared fixed
    rw [ActiveFlow.refine_model]
    apply Integer.Ranges.refineName_other
    intro same
    rcases allowed with zero | reads
    · omega
    · rw [← same, readsFlowBounds_fixed.mpr ⟨mutable, declared, fixed⟩] at reads
      contradiction
  · simpa only [ActiveFlow.refine_model] using Integer.Ranges.refineName_bounded
      (index := target) (operator := operator) (threshold := threshold) (truth := truth) ready.bounded
  · simpa only [ActiveFlow.refine_model] using Integer.Ranges.refineName_refines
      (index := target) (operator := operator) (threshold := threshold) (truth := truth) ready.contained
  · intro index bounds mutable found
    rw [ActiveFlow.refine_model] at found
    change flow.model.scalars.refineName target operator threshold truth index = some bounds at found
    cases present : flow.model.scalars index with
    | none =>
        rw [Integer.Ranges.refineName_none present] at found
        contradiction
    | some incoming =>
        obtain ⟨result, resultFound, nonempty⟩ := Integer.Ranges.refineName_nonempty
          (target := target) (operator := operator) (threshold := threshold) (truth := truth)
          ⟨incoming, present, ready.nonempty index incoming mutable present⟩
        rw [resultFound] at found
        cases found
        exact nonempty

theorem FlowReady.join_context {names declarations left right elaborating}
    (base : ContextReady names declarations elaborating) (a : FlowReady names declarations left)
    (b : FlowReady names declarations right) : FlowReady names declarations (left.join right) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply overlayCompatible_of_preserved a.compatible
      ((ActiveFlow.join_count _ _ (a.compatible.count.trans b.compatible.count.symm)).trans a.compatible.count)
    intro index positive bounded mutable declared fixed
    have l := a.compatible.fixed_cell index positive bounded mutable declared fixed
    have r := b.compatible.fixed_cell index positive bounded mutable declared fixed
    rw [ActiveFlow.join_model]
    exact (Integer.Ranges.join_fixed l r (base.declarationsNonempty index positive declared)).trans l.symm
  · simpa only [ActiveFlow.join_model, Flow.join] using Integer.Ranges.join_bounded a.bounded b.bounded
  · simpa only [ActiveFlow.join_model, Flow.join] using Integer.Ranges.join_refines a.contained b.contained
  · intro index bounds mutable found
    rw [ActiveFlow.join_model] at found
    change (left.model.scalars.join right.model.scalars) index = some bounds at found
    unfold Integer.Ranges.join at found
    split at found
    · rename_i l r leftFound rightFound
      cases found
      obtain ⟨result, resultFound, nonempty⟩ := Integer.Ranges.join_nonempty
        ⟨l, leftFound, a.nonempty index l mutable leftFound⟩
        ⟨r, rightFound, b.nonempty index r mutable rightFound⟩
      have same : result = l.join r := by
        simpa only [Integer.Ranges.join, leftFound, rightFound, Option.some.injEq] using resultFound.symm
      simpa only [same] using nonempty
    · contradiction

theorem FlowReady.join {names declarations left right}
    (base : BaseReady names declarations) (a : FlowReady names declarations left)
    (b : FlowReady names declarations right) : FlowReady names declarations (left.join right) :=
  FlowReady.join_context base.toContextReady a b

end ScalarMetadata

def ConditionResult.FlowReady (context : ParseContext) (result : ConditionResult) : Prop :=
  ScalarMetadata.FlowReady context.scalarNames context.declarationCount result.whenTrue ∧
    ScalarMetadata.FlowReady context.scalarNames context.declarationCount result.whenFalse

theorem invalidCondition_flowReady {context : ParseContext} {facts : ActiveFlow}
    (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount facts) :
    (invalidCondition facts).FlowReady context := ⟨ready.withPath _, ready.withPath _⟩

private theorem bareTarget_allowed (text : Source) (context : ParseContext) (position after : Nat) :
    bareTarget text context position after = 0 ∨
      ScalarMetadata.readsFlowBounds (ScalarExpression.binding context.scalarNames (bareTarget text context position after))
        (bareTarget text context position after) context.declarationCount = true := by
  unfold bareTarget
  try dsimp only
  split
  · rename_i selected
    exact Or.inr selected.2.2
  · exact Or.inl rfl

theorem scalarCondition_flowReady {text context position rightPosition facts left right operator}
    (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount facts) :
    (scalarCondition text context position rightPosition facts left right operator).FlowReady context := by
  unfold scalarCondition ConditionResult.FlowReady
  try dsimp only
  constructor <;> apply ScalarMetadata.FlowReady.refine ready
  all_goals
    split
    · exact bareTarget_allowed ..
    · split
      · exact bareTarget_allowed ..
      · exact Or.inl rfl

theorem chainContext_flowReady {context : ParseContext} {result : ConditionResult}
    (ready : result.FlowReady context) (operator : ChainKind) (incoming : ActiveFlow)
    (incomingReady : ScalarMetadata.FlowReady context.scalarNames context.declarationCount incoming) :
    ScalarMetadata.FlowReady context.scalarNames context.declarationCount (chainContext result operator incoming) := by
  cases operator
  · exact ready.1
  · exact ready.2
  all_goals exact incomingReady

theorem chainJoin_flowReady {context : ParseContext} {left right : ConditionResult}
    (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
    (a : left.FlowReady context) (b : right.FlowReady context) (operator : ChainKind) (incoming : ActiveFlow)
    (incomingReady : ScalarMetadata.FlowReady context.scalarNames context.declarationCount incoming) :
    (chainJoin left right operator incoming).FlowReady context := by
  cases operator
  · exact ⟨b.1, ScalarMetadata.FlowReady.join_context base a.2 b.2⟩
  · exact ⟨ScalarMetadata.FlowReady.join_context base a.1 b.1, b.2⟩
  all_goals exact ⟨incomingReady, incomingReady⟩

mutual
  theorem primary_flowReady (text : Source) (context : ParseContext) (position : Nat) (facts : ActiveFlow)
      (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
      (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount facts)
      (initials : ArrayBindings.Initials := []) :
      (readPrimary text context position facts initials).FlowReady context := by
    rw [readPrimary]
    split
    · exact invalidCondition_flowReady ready
    · try dsimp only
      split
      · split
        · try dsimp only
          split
          · exact invalidCondition_flowReady ready
          · exact condition_flowReady text context _ facts base ready initials
        · exact invalidCondition_flowReady ready
      · split
        · exact ⟨ready, ready⟩
        · split
          · exact ⟨ready, ready⟩
          · split
            · exact invalidCondition_flowReady ready
            · try dsimp only
              split
              · exact invalidCondition_flowReady ready
              · exact ⟨ready.withPath _, ready.withPath _⟩
  termination_by (remainingAt text position, 1)

  theorem booleanFactor_flowReady (text : Source) (context : ParseContext) (position : Nat) (facts : ActiveFlow)
      (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
      (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount facts)
      (initials : ArrayBindings.Initials := []) :
      (readBooleanFactor text context position facts initials).FlowReady context := by
    rw [readBooleanFactor]
    split
    · exact primary_flowReady text context position facts base ready initials
    · split
      · have next := primary_flowReady text context (fixedAfter text position "not" true) facts base ready initials
        exact ⟨next.2, next.1⟩
      · exact invalidCondition_flowReady ready
  termination_by (remainingAt text position, 2)

  theorem booleanRelation_flowReady (text : Source) (context : ParseContext) (position : Nat) (facts : ActiveFlow)
      (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
      (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount facts)
      (initials : ArrayBindings.Initials := []) :
      (readBooleanRelation text context position facts initials).FlowReady context := by
    rw [readBooleanRelation]
    try dsimp only
    split
    · exact invalidCondition_flowReady ready
    · split
      · exact booleanFactor_flowReady text context position facts base ready initials
      · split
        · exact invalidCondition_flowReady ready
        · split
          · try dsimp only
            split
            · exact invalidCondition_flowReady ready
            · exact ⟨ready, ready⟩
          · exact invalidCondition_flowReady ready
  termination_by (remainingAt text position, 3)

  theorem relation_flowReady (text : Source) (context : ParseContext) (position : Nat) (facts : ActiveFlow)
      (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
      (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount facts)
      (initials : ArrayBindings.Initials := []) :
      (readRelation text context position facts initials).FlowReady context := by
    rw [readRelation]
    split
    · exact invalidCondition_flowReady ready
    · try dsimp only
      split
      · exact booleanRelation_flowReady text context position facts base ready initials
      · try dsimp only
        split
        · try dsimp only
          split
          · exact invalidCondition_flowReady ready
          · exact ⟨ready.withPath _, ready.withPath _⟩
        · try dsimp only
          split
          · try dsimp only
            split
            · exact invalidCondition_flowReady ready
            · exact scalarCondition_flowReady ready
          · try dsimp only
            split
            · exact booleanRelation_flowReady text context position facts base ready initials
            · try dsimp only
              split
              · try dsimp only
                split
                · exact invalidCondition_flowReady ready
                · try dsimp only
                  split
                  · exact invalidCondition_flowReady ready
                  · try dsimp only
                    by_cases equal : (comparisonAt text (readStringInFlow text context position facts initials).after).operator == Comparison.eq
                    · simp only [equal, ↓reduceIte]
                      exact ⟨ready.withPath _, ready⟩
                    · simp only [equal, Bool.false_eq_true, ↓reduceIte]
                      exact ⟨ready, ready.withPath _⟩
              · try dsimp only
                split
                · unfold characterCondition
                  dsimp only
                  split
                  · exact invalidCondition_flowReady ready
                  · exact ⟨ready, ready⟩
                · exact booleanRelation_flowReady text context position facts base ready initials
  termination_by (remainingAt text position, 4)

  theorem tail_flowReady (text : Source) (context : ParseContext) (result : ConditionResult)
      (chained : Option ChainKind) (incoming : ActiveFlow)
      (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
      (valid : result.FlowReady context)
      (incomingReady : ScalarMetadata.FlowReady context.scalarNames context.declarationCount incoming)
      (initials : ArrayBindings.Initials := []) (originalStart : Nat := 0) :
      (conditionTail text context result chained incoming initials originalStart).FlowReady context := by
    have invalid := invalidCondition_flowReady valid.1
    rw [conditionTail]
    split
    · exact invalid
    · split
      · exact valid
      · try dsimp only
        split
        · exact invalid
        · try dsimp only
          split
          · exact invalid
          · split
            · try dsimp only
              split
              · exact invalid
              · try dsimp only
                split
                · exact tail_flowReady text context _ _ incoming base
                    (chainJoin_flowReady base valid
                      (relation_flowReady text context _ _ base
                        (chainContext_flowReady valid _ incoming incomingReady) initials)
                      _ incoming incomingReady) incomingReady initials originalStart
                · exact invalid
            · exact invalid
  termination_by (remainingAt text result.after, 6)

  theorem condition_flowReady (text : Source) (context : ParseContext) (position : Nat) (facts : ActiveFlow)
      (base : ScalarMetadata.ContextReady context.scalarNames context.declarationCount context.elaborating)
      (ready : ScalarMetadata.FlowReady context.scalarNames context.declarationCount facts)
      (initials : ArrayBindings.Initials := []) :
      (readCondition text context position facts initials).FlowReady context := by
    rw [readCondition]
    split
    · exact invalidCondition_flowReady ready
    · split
      · try dsimp only
        split
        · exact invalidCondition_flowReady ready
        · exact tail_flowReady text context _ none facts base (relation_flowReady text context position facts base ready initials) ready initials position
      · exact invalidCondition_flowReady ready
  termination_by (remainingAt text position, 5)
end

end Silver.Predicate
