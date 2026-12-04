module

public import Silver.ScalarCallMixedInheritedConditions

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate

def outcome (result : ConditionResult) (truth : Bool) : ActiveFlow := if truth then result.whenTrue else result.whenFalse

def outcomeFlows (model : ActiveFlow → Flow) (result : ConditionResult) : OutcomeFlows :=
  fun truth => model (outcome result truth)

def reachedFlow (op : ChainKind) (incoming : Flow) (branches : OutcomeFlows) : Flow :=
  match op with
  | .shortAnd => branches true
  | .shortOr => branches false
  | .eagerAnd | .eagerOr | .eagerXor => incoming

theorem reachedFlow_eq (model : ActiveFlow → Flow) (facts : ActiveFlow) (result : ConditionResult) (op : ChainKind) :
    reachedFlow op (model facts) (outcomeFlows model result) = model (chainContext result op facts) := by
  cases op <;> rfl

def chainFlows (op : ChainKind) (incoming : Flow) (l r : OutcomeFlows) : OutcomeFlows :=
  match op with
  | .shortAnd => shortCircuitFlows true l r
  | .shortOr => shortCircuitFlows false l r
  | .eagerAnd | .eagerOr | .eagerXor => fun _ => incoming

theorem logicalTerm_analyze {caller : Caller} {checker : Checker} {incoming : Flow} {left right : BooleanOperand} {l r : OutcomeFlows} (op : ChainKind)
    (first : left.analyze caller checker incoming = some l)
    (second : right.analyze caller checker (reachedFlow op incoming l) = some r) :
    (logicalTerm op left right).analyze caller checker incoming = some (chainFlows op incoming l r) := by
  cases op <;> simp only [logicalTerm, chainFlows, reachedFlow, BooleanOperand.analyze, first, Option.bind_some] at second ⊢ <;> rw [second] <;> rfl

structure ActiveBranches (ctx : ParseContext) (model : ActiveFlow → Flow) (facts : ActiveFlow) (checker : Checker)
    (term : BooleanOperand) (result : ConditionResult) : Prop where
  checked : term.analyze (callerAt ctx) checker (model facts) = some (outcomeFlows model result)
  compatible : ∀ truth, ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount (outcome result truth)
  bounded : ∀ truth, (outcome result truth).path.Bounded

theorem chainContext_closed {P : ActiveFlow → Prop} {result facts} (op : ChainKind)
    (incoming : P facts) (branches : ∀ truth, P (outcome result truth)) : P (chainContext result op facts) := by
  cases op with
  | shortAnd => exact branches true
  | shortOr => exact branches false
  | eagerAnd | eagerOr | eagerXor => exact incoming

theorem chainJoin_closed {P : ActiveFlow → Prop} {l r facts} (op : ChainKind)
    (closed : ∀ {a b}, P a → P b → P (a.join b)) (incoming : P facts)
    (left : ∀ truth, P (outcome l truth)) (right : ∀ truth, P (outcome r truth)) :
    ∀ truth, P (outcome (chainJoin l r op facts) truth) := by
  intro truth
  cases op <;> cases truth <;> first
    | exact incoming
    | exact right true
    | exact right false
    | exact closed (left true) (right true)
    | exact closed (left false) (right false)

theorem chainFlows_eq (model : ActiveFlow → Flow) (mapped : ∀ a b, model (a.join b) = (model a).join (model b))
    (facts : ActiveFlow) (l r : ConditionResult) (op : ChainKind) :
    outcomeFlows model (chainJoin l r op facts) = chainFlows op (model facts) (outcomeFlows model l) (outcomeFlows model r) := by
  funext truth
  cases op <;> cases truth <;> first | rfl | exact mapped _ _

theorem joined_compatible {ctx : ParseContext} {left right : ActiveFlow}
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (a : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount left)
    (b : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount right) :
    ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount (left.join right) := by
  apply ScalarMetadata.overlayCompatible_of_preserved a
    ((ActiveFlow.join_count _ _ (a.count.trans b.count.symm)).trans a.count)
  intro index positive bound immutable declared fixed
  have l := a.fixed_cell index positive bound immutable declared fixed
  have r := b.fixed_cell index positive bound immutable declared fixed
  rw [ActiveFlow.join_model]
  exact (Integer.Ranges.join_fixed l r (base.declarationsNonempty index positive declared)).trans l.symm

/-- Successive original operators may continue from these native outcomes.
The flow interpretation is also usable for interval-valued initializer cells. -/
theorem ActiveBranches.chain {ctx : ParseContext} {model : ActiveFlow → Flow} {facts checker left right l r}
    (op : ChainKind) (mapped : ∀ a b, model (a.join b) = (model a).join (model b))
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded)
    (first : ActiveBranches ctx model facts checker left l)
    (second : ActiveBranches ctx model (chainContext l op facts) checker right r) :
    ActiveBranches ctx model facts checker (logicalTerm op left right) (chainJoin l r op facts) := by
  constructor
  · rw [chainFlows_eq model mapped facts l r op]
    apply logicalTerm_analyze op first.checked
    rw [reachedFlow_eq model facts l op]
    exact second.checked
  · exact chainJoin_closed op (joined_compatible base) compatible first.compatible second.compatible
  · exact chainJoin_closed (P := fun f => f.path.Bounded) op
      (fun a b => PathFacts.Context.join_bounded a b) within first.bounded second.bounded

theorem existing_branches {ctx : ParseContext} {facts : ActiveFlow} {initials : ArrayBindings.Initials} {condition result}
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) (meaning : ConditionMeaning ctx facts condition result initials)
    (counts : result.Counts facts.count) (checker : Checker) :
    ActiveBranches ctx (fun f => ctx.flow f initials) facts checker (.existing condition) result := by
  have outputs := meaning.compatible base compatible (counts.1.trans compatible.count) (counts.2.trans compatible.count)
  constructor
  · change (if condition.checkBounds ctx.names.shape ctx.analysis (ctx.flow facts initials)
       (ArrayBindings.booleanAnalysis ctx.arrayNames (BooleanBindings.analysis ctx.booleanNames)) then
       some (condition.refine ctx.names.shape ctx.analysis (ctx.flow facts initials)) else none) = _
    simp only [meaning.checked, ↓reduceIte]
    apply congrArg some
    funext truth
    cases truth
    · exact meaning.whenFalse.symm
    · exact meaning.whenTrue.symm
  · intro truth
    cases truth
    · exact outputs.2
    · exact outputs.1
  · intro truth
    cases truth
    · change (ctx.flow result.whenFalse initials).path.Bounded
      rw [meaning.whenFalse]
      exact Condition.refine_bounded within _ _ _ _
    · change (ctx.flow result.whenTrue initials).path.Bounded
      rw [meaning.whenTrue]
      exact Condition.refine_bounded within _ _ _ _

theorem opaque_branches {ctx : ParseContext} {model : ActiveFlow → Flow} {facts : ActiveFlow} {checker : Checker} {key : Key} {after}
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (within : facts.path.Bounded)
    (kind : key.kind = .boolean) (selected : checker (model facts) key = some .boolean) :
    ActiveBranches ctx model facts checker (.call key) ⟨after, facts, facts⟩ := by
  constructor
  · simp only [BooleanOperand.analyze, kind, selected, and_self, ↓reduceIte]
    apply congrArg some
    funext truth
    cases truth <;> rfl
  · intro truth
    cases truth <;> exact compatible
  · intro truth
    cases truth <;> exact within

theorem original_relation_branches {text : Source} {ctx : ParseContext} {p facts condition result initials}
    (normal : Compose.NamesNormal ctx.names) (nv : Compose.Expressions.ValidNames text ctx.names)
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating) (arrays : ctx.ArraysReady text)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (within : facts.path.Bounded)
    (source : Predicate.RelationAt text ctx p facts condition result initials) (checker : Checker) :
    ActiveBranches ctx (fun f => ctx.flow f initials) facts checker (.existing condition) result := by
  have meaning := (relation_valid normal nv base arrays compatible within source).1
  have counts := relation_counts text ctx p facts initials
  rw [relation_complete source] at counts
  exact existing_branches base compatible within meaning counts checker

/-- The right-hand relation is read with the physical flow produced by the
left reading and the particular original operator. This includes inherited
String/Character/index and length checks whose success depends on the guard. -/
theorem reached_inherited_relation {file : OriginalFile} {ctx : ParseContext} {facts : ActiveFlow}
    {initials : ArrayBindings.Initials} {checker : Checker} {left : BooleanOperand} {leftResult : ConditionResult} {op after}
    (normal : Compose.NamesNormal ctx.names) (tv : Compose.Expressions.ValidText file.prefixBytes)
    (nv : Compose.Expressions.ValidNames file.prefixBytes ctx.names)
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating) (arrays : ctx.ArraysReady file.prefixBytes)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (within : facts.path.Bounded)
    (branches : ActiveBranches ctx (fun f => ctx.flow f initials) facts checker left leftResult)
    (endBound : leftResult.after ≤ file.prefixBytes.length + 1)
    (token : (logical file.prefixBytes).At leftResult.after after op)
    (success : (Predicate.readRelation file.prefixBytes ctx after (chainContext leftResult op facts) initials).after ≠ 0) :
    let reached := chainContext leftResult op facts
    let rightResult := Predicate.readRelation file.prefixBytes ctx after reached initials
    ∃ right, Predicate.RelationAt file.prefixBytes ctx after reached right rightResult initials ∧
      ConditionMeaning ctx reached right rightResult initials ∧
      ActiveBranches ctx (fun f => ctx.flow f initials) facts checker (logicalTerm op left (.existing right))
        (chainJoin leftResult rightResult op facts) := by
  dsimp only
  have limits := (logical file.prefixBytes).bounds endBound token
  have ready := chainContext_closed op compatible branches.compatible
  have path := chainContext_closed (P := fun f => f.path.Bounded) op within branches.bounded
  obtain ⟨⟨right, source⟩, _⟩ := relation_sound file.prefixBytes ctx after _ tv nv limits.2 success
  have meaning := (relation_valid normal nv base arrays ready path source).1
  have next := original_relation_branches normal nv base arrays ready path source checker
  exact ⟨right, source, meaning, ActiveBranches.chain op (fun a b => ctx.flow_join a b initials) base compatible within branches next⟩

end Silver.ScalarFunctions.Occurrence.Mixed
