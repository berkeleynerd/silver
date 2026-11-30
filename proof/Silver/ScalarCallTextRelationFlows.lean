module

public import Silver.ScalarCallMixedTextRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Compose Initializers

def textBranch (facts : ActiveFlow) (op : TextOperator) (a b : LengthSummary) (truth : Bool) : ActiveFlow :=
  match op with
  | .character _ => facts
  | .string unequal =>
      if unequal != truth then {facts with path := refineLengthOverlap facts.path a b} else facts

def textResult (facts : ActiveFlow) (op : TextOperator) (a b : LengthSummary) (after : Nat) : ConditionResult :=
  ⟨after, textBranch facts op a b true, textBranch facts op a b false⟩

theorem textResult_outcome (facts : ActiveFlow) (op : TextOperator) (a b : LengthSummary) (after : Nat)
    (truth : Bool) : outcome (textResult facts op a b after) truth = textBranch facts op a b truth := by
  cases truth <;> rfl

theorem textBranch_flow (model : ActiveFlow → Flow) (facts : ActiveFlow) (op : TextOperator)
    (a b : LengthSummary) (truth : Bool) (path : (model facts).path = facts.path)
    (update : ∀ p, model {facts with path := p} = {model facts with path := p}) :
    model (textBranch facts op a b truth) = op.outcome (model facts) a b truth := by
  cases op with
  | character => rfl
  | string unequal =>
      cases unequal <;> cases truth <;> first
      | rfl
      | change model {facts with path := refineLengthOverlap facts.path a b} =
          {model facts with path := refineLengthOverlap (model facts).path a b}
        rw [path]
        exact update _

theorem textBranch_compatible {ctx : ParseContext} {facts : ActiveFlow}
    (incoming : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (op : TextOperator) (a b : LengthSummary) (truth : Bool) :
    ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount (textBranch facts op a b truth) := by
  cases op with
  | character => exact incoming
  | string unequal =>
      cases unequal <;> cases truth <;> exact ⟨incoming.count, incoming.immutable⟩

theorem textBranch_bounded {facts : ActiveFlow} (incoming : facts.path.Bounded)
    (op : TextOperator) (a b : LengthSummary) (truth : Bool) :
    (textBranch facts op a b truth).path.Bounded := by
  cases op with
  | character => exact incoming
  | string unequal =>
      cases unequal <;> cases truth <;> first | exact incoming | exact refineLengthOverlap_bounded incoming _ _

/-- The actual predicate branch retains the latent String-length equality only
on the outcome where the evaluated bytes agree. Character comparisons preserve
both incoming paths, including all scalar/array intervals. -/
theorem text_active_branches {ctx : ParseContext} {facts : ActiveFlow} {checker : Checker}
    {relation : TextRelation} {a b : LengthSummary} {after : Nat} (model : ActiveFlow → Flow)
    (path : (model facts).path = facts.path)
    (update : ∀ p, model {facts with path := p} = {model facts with path := p})
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded)
    (left : relation.left.inferLength relation.names (callerAt ctx) checker (model facts) = some a)
    (right : relation.right.inferLength relation.names (callerAt ctx) checker (model facts) = some b)
    (fits : relation.op.accepts facts.path a b = true) :
    ActiveBranches ctx model facts checker (.textCompare relation) (textResult facts relation.op a b after) := by
  constructor
  · change relation.analyze (callerAt ctx) checker (model facts) = _
    simp only [TextRelation.analyze, left, right, Bind.bind, Option.bind, path,
      (textPathBounded_iff _).mpr within, fits, Bool.true_and, ↓reduceIte]
    apply congrArg some
    funext truth
    unfold outcomeFlows
    rw [textResult_outcome]
    exact (textBranch_flow model facts relation.op a b truth path update).symm
  · intro truth
    rw [textResult_outcome]
    exact textBranch_compatible (ctx := ctx) compatible _ _ _ _
  · intro truth
    rw [textResult_outcome]
    exact textBranch_bounded within _ _ _ _

theorem checked_text_branches {ctx : ParseContext} {facts : ActiveFlow} {checker : Checker} {initials : ArrayBindings.Initials}
    {relation : TextRelation} {a b : LengthSummary} {after : Nat}
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded)
    (left : relation.left.inferLength relation.names (callerAt ctx) checker (ctx.flow facts initials) = some a)
    (right : relation.right.inferLength relation.names (callerAt ctx) checker (ctx.flow facts initials) = some b)
    (fits : relation.op.accepts facts.path a b = true) :
    ActiveBranches ctx (fun f => ctx.flow f initials) facts checker (.textCompare relation)
      (textResult facts relation.op a b after) :=
  text_active_branches _ rfl (fun _ => rfl) compatible within left right fits

end Silver.ScalarFunctions.Occurrence.Mixed
