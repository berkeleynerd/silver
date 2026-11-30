module

public import Silver.ScalarCallReachedRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate

/-- Attach the physical outcomes to a separately recognized original operand. -/
def checkedRelations (syntaxAt : ActiveFlow → Grammar text BooleanOperand)
    (branches : ActiveFlow → Parsed BooleanOperand → Option (ActiveFlow × ActiveFlow)) : ConditionGrammar text where
  read := fun f p => do
    let v ← (syntaxAt f).read p
    let pair ← branches f v
    some ⟨v, pair.1, pair.2⟩
  At := fun f p r => (syntaxAt f).At p r.original ∧ branches f r.original = some (r.whenTrue, r.whenFalse)
  recognizes := by
    intro f p r bounded
    constructor
    · intro found
      obtain ⟨v, parsed, rest⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨⟨t, e⟩, branch, done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      exact ⟨((syntaxAt f).recognizes bounded).mp parsed, branch⟩
    · rintro ⟨parsed, branch⟩
      exact Option.bind_eq_some_iff.mpr ⟨_, ((syntaxAt f).recognizes bounded).mpr parsed,
        Option.bind_eq_some_iff.mpr ⟨_, branch, rfl⟩⟩
  bounds := fun bounded parsed => (syntaxAt _).bounds bounded parsed.1

private theorem candidate_slot {ctx : ParseContext} {l r : Integer.Expr} {b index value}
    (selected : Integer.guardCandidate ctx.analysis l r b = some (index, value)) :
    index ≤ ctx.scalarNames.length ∧
      ScalarMetadata.readsFlowBounds (ScalarExpression.binding ctx.scalarNames index) index ctx.declarationCount = true := by
  cases l <;> simp only [Integer.guardCandidate] at selected <;> try contradiction
  split at selected
  · rename_i allowed
    cases selected
    simp only [Bool.and_eq_true, decide_eq_true_eq] at allowed
    have refined := allowed.1.1
    change ArrayBindings.refinability _ (ScalarMetadata.refinable ctx.scalarNames ctx.declarationCount) _ = true at refined
    unfold ArrayBindings.refinability at refined
    split at refined
    · contradiction
    · simp only [ScalarMetadata.refinable, Bool.and_eq_true, decide_eq_true_eq] at refined
      exact ⟨refined.1.2, refined.2⟩
  · contradiction

private theorem refine_compatible {ctx : ParseContext} {facts : ActiveFlow} {index op threshold truth}
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (reads : ScalarMetadata.readsFlowBounds (ScalarExpression.binding ctx.scalarNames index) index ctx.declarationCount = true) :
    ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount (facts.refine index op threshold truth) := by
  apply ScalarMetadata.overlayCompatible_of_preserved compatible ((ActiveFlow.refine_count ..).trans compatible.count)
  intro other _ _ immutable declared fixed
  rw [ActiveFlow.refine_model]
  apply Integer.Ranges.refineName_other
  intro eq
  rw [← eq, ScalarMetadata.readsFlowBounds_fixed.mpr ⟨immutable, declared, fixed⟩] at reads
  contradiction

/-- Calls have nonstatic results. A guard can refine exactly the bare source
target paired with a static singleton threshold, on either side of the test. -/
def comparisonBranch (ctx : ParseContext) (facts : ActiveFlow) (op : Integer.Comparison)
    (left right : IntegerOperand) (lo hi : Integer.Interval) (truth : Bool) : ActiveFlow :=
  match left.callFree, right.callFree with
  | some l, some r =>
    match Integer.guardCandidate ctx.analysis l r hi with
    | some (index, threshold) => facts.refine index op threshold truth
    | none => match Integer.guardCandidate ctx.analysis r l lo with
      | some (index, threshold) => facts.refine index op.swap threshold truth
      | none => facts
  | _, _ => facts

def ModelsRefinement (ctx : ParseContext) (model : ActiveFlow → Flow) : Prop :=
  ∀ facts index op value truth, index ≤ ctx.scalarNames.length →
    model (facts.refine index op value truth) =
      {model facts with scalars := (model facts).scalars.refineName index op value truth}

theorem modelsRefinement_flow (ctx : ParseContext) (initials : ArrayBindings.Initials)
    (size : ctx.scalarNames.length ≤ ArrayBindings.scalarLimit) : ModelsRefinement ctx (fun f => ctx.flow f initials) :=
  fun facts index op value truth low => ctx.flow_refine facts index op value truth (Nat.le_trans low size) initials

private theorem callFree_infer {term : IntegerOperand} {plain : Integer.Expr} (read : term.callFree = some plain)
    (checker : Checker) (flow : Flow) : term.infer checker flow = plain.infer flow.scalars :=
  (term.callFree_agrees read checker (fun _ _ => none) flow
    ⟨Bindings.emptyValues, [], false, Integer.emptyStore, Boolean.emptyStore⟩ (fun _ => false)).1

theorem comparisonBranch_properties {ctx : ParseContext} {model : ActiveFlow → Flow} {facts : ActiveFlow}
    {checker : Checker} {left right : IntegerOperand} {lo hi : Integer.Interval} (op : Integer.Comparison) (truth : Bool)
    (refines : ModelsRefinement ctx model)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (l : left.infer checker (model facts) = some lo)
    (r : right.infer checker (model facts) = some hi) :
    let output := comparisonBranch ctx facts op left right lo hi truth
    model output = comparisonFlows (callerAt ctx) (model facts) op left right truth ∧
      ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount output ∧ output.path.Bounded := by
  cases erasedL : left.callFree with
  | none => exact ⟨by simp [comparisonBranch, comparisonFlows, erasedL], by simpa [comparisonBranch, erasedL] using compatible,
      by simpa [comparisonBranch, erasedL] using within⟩
  | some a =>
    cases erasedR : right.callFree with
    | none => simp [comparisonBranch, comparisonFlows, erasedL, erasedR, compatible, within]
    | some b =>
      rw [callFree_infer erasedL] at l
      rw [callFree_infer erasedR] at r
      simp only [comparisonBranch, comparisonFlows, erasedL, erasedR, Integer.refineComparison, callerAt, l, r]
      cases first : Integer.guardCandidate ctx.analysis a b hi with
      | some pair =>
        obtain ⟨index, threshold⟩ := pair
        have slot := candidate_slot first
        exact ⟨refines _ _ _ _ _ slot.1, refine_compatible compatible slot.2, by simpa only [ActiveFlow.refine_path] using within⟩
      | none =>
        cases second : Integer.guardCandidate ctx.analysis b a lo with
        | none => exact ⟨rfl, compatible, within⟩
        | some pair =>
          obtain ⟨index, threshold⟩ := pair
          have slot := candidate_slot second
          exact ⟨refines _ _ _ _ _ slot.1, refine_compatible compatible slot.2, by simpa only [ActiveFlow.refine_path] using within⟩

def scalarOutcomes (ctx : ParseContext) (model : ActiveFlow → Flow) (bodies : Bodies)
    (facts : ActiveFlow) (v : Parsed BooleanOperand) : Option (ActiveFlow × ActiveFlow) :=
  match v.value.term with
  | .scalarCompare op left right => do
      let checker := checkAt (expressionActualOps (callerAt ctx)) v.value.entries bodies
      let lo ← left.infer checker (model facts)
      let hi ← right.infer checker (model facts)
      some (comparisonBranch ctx facts op left right lo hi true, comparisonBranch ctx facts op left right lo hi false)
  | _ => none

def reachedScalar (ctx : ParseContext) (integers : ActiveFlow → Grammar text IntegerOperand)
    (model : ActiveFlow → Flow) (bodies : Bodies) : ConditionGrammar text :=
  checkedRelations (fun facts => relations (integers facts) integerRelation) (scalarOutcomes ctx model bodies)

theorem reachedScalar_valid {file : OriginalFile} {ctx : ParseContext} {model bodies}
    {integers : ActiveFlow → Grammar file.prefixBytes IntegerOperand} (refines : ModelsRefinement ctx model)
    (ints : ∀ f, ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount f → f.path.Bounded →
      (integers f).Original (callerAt ctx) ExpressionActual.integer) : (reachedScalar ctx integers model bodies).Valid ctx model bodies := by
  intro p facts read started bounded compatible within source
  have span := (reachedScalar ctx integers model bodies).bounds bounded source
  obtain ⟨parsed, branches⟩ := source
  have original := relations_original (ints facts compatible within) (integerRelation_original _) started bounded parsed
  refine ⟨span.1, span.2, original, ?_⟩
  cases read with
  | mk v yes no =>
    change scalarOutcomes ctx model bodies facts v = some (yes, no) at branches
    unfold scalarOutcomes at branches
    split at branches
    · rename_i op left right term
      obtain ⟨lo, l, rest⟩ := Option.bind_eq_some_iff.mp branches
      obtain ⟨hi, r, done⟩ := Option.bind_eq_some_iff.mp rest
      cases done
      have both := fun truth => comparisonBranch_properties op truth refines compatible within l r
      refine ⟨?_, ?_, ?_⟩
      · dsimp only
        rw [term]
        simp only [BooleanOperand.analyze, l, r, Option.isSome_some, Bool.and_self, ↓reduceIte]
        apply congrArg some; funext truth
        cases truth <;> exact (both _).1.symm
      · intro truth; cases truth <;> exact (both _).2.1
      · intro truth; cases truth <;> exact (both _).2.2
    · contradiction

end Silver.ScalarFunctions.Occurrence.Mixed
