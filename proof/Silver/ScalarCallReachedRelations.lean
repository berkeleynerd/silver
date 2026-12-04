module

public import Silver.ScalarCallReachedChain

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Compose Initializers

/-- Original text operands, their actual joint call table and the two physical
outcomes selected by the comparison. The operand grammar is chosen anew at
each reached flow. -/
def TextConditionAt (ctx : ParseContext) (g : Grammar text IntegerOperand) (kind : TextKind)
    (model : ActiveFlow → Flow) (bodies : Bodies) (facts : ActiveFlow) (p : Nat) (r : ConditionReading) : Prop :=
  let check := checkAt (expressionActualOps (callerAt ctx)) r.original.value.entries bodies
  ctx.pure = false ∧ (originalTextRelations ctx g kind).At p r.original ∧
    ∃ rel left right, r.original.value.term = .textCompare rel ∧
      rel.left.inferLength rel.names (callerAt ctx) check (model facts) = some left ∧
      rel.right.inferLength rel.names (callerAt ctx) check (model facts) = some right ∧
      (rel.operandsFit && rel.op.accepts facts.path left right &&
        StringPrefixes.pair ctx.elaborating kind rel (callerAt ctx) check (model facts)) = true ∧
      r.whenTrue = textBranch facts rel.op left right true ∧ r.whenFalse = textBranch facts rel.op left right false

theorem readTextCondition_iff {ctx : ParseContext} {g : Grammar text IntegerOperand} {kind model bodies facts p r}
    (bounded : p ≤ text.length + 1) :
    readTextCondition ctx g kind p facts model bodies = some r ↔ TextConditionAt ctx g kind model bodies facts p r := by
  constructor
  · intro found
    unfold readTextCondition at found
    split at found
    · contradiction
    · rename_i impure
      obtain ⟨parsed, read, rest⟩ := Option.bind_eq_some_iff.mp found
      have source := ((originalTextRelations ctx g kind).recognizes bounded).mp read
      have shape : ∃ rel, parsed.value.term = .textCompare rel := by cases source; exact ⟨_, rfl⟩
      obtain ⟨rel, term⟩ := shape
      rw [term] at rest
      obtain ⟨left, l, rest⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨right, h, done⟩ := Option.bind_eq_some_iff.mp rest
      split at done
      · cases done
        exact ⟨Bool.eq_false_iff.mpr impure, source, rel, left, right, term, l, h, by assumption, rfl, rfl⟩
      · contradiction
  · rintro ⟨impure, source, rel, left, right, term, l, h, fits, trueFlow, falseFlow⟩
    cases r with
    | mk original t f =>
      dsimp only at trueFlow falseFlow term l h source
      subst t; subst f
      simp only [readTextCondition, impure, Bool.false_eq_true, ↓reduceIte,
        ((originalTextRelations ctx g kind).recognizes bounded).mpr source, Bind.bind, Option.bind, term, l, h, fits]

def reachedText (ctx : ParseContext) (integers : ActiveFlow → Grammar text IntegerOperand) (kind : TextKind)
    (model : ActiveFlow → Flow) (bodies : Bodies) : ConditionGrammar text where
  read := fun facts p => readTextCondition ctx (integers facts) kind p facts model bodies
  At := fun facts p r => TextConditionAt ctx (integers facts) kind model bodies facts p r
  recognizes := readTextCondition_iff
  bounds := fun bounded source => (originalTextRelations ctx _ kind).bounds bounded source.2.1

theorem reachedText_valid {file : OriginalFile} {ctx : ParseContext}
    {integers : ActiveFlow → Grammar file.prefixBytes IntegerOperand} {kind bodies model}
    (names : NamesBoundsValid ctx.names)
    (ints : ∀ facts, ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts → facts.path.Bounded →
      (integers facts).Original (callerAt ctx) ExpressionActual.integer)
    (path : ∀ facts, (model facts).path = facts.path)
    (update : ∀ (facts : ActiveFlow) p, model {facts with path := p} = {model facts with path := p}) :
    (reachedText ctx integers kind model bodies).Valid ctx model bodies := by
  intro p facts r started bounded compatible within source
  have span := (reachedText ctx integers kind model bodies).bounds bounded source
  obtain ⟨_, original, branches⟩ := readTextCondition_sound started bounded names (ints facts compatible within)
    compatible within (path facts) (update facts) ((readTextCondition_iff bounded).mpr source)
  exact ⟨span.1, span.2, original, branches⟩

def originalCondition (c : Condition) (result : ConditionResult) : ConditionReading :=
  ⟨inheritedCondition result.after c, result.whenTrue, result.whenFalse⟩

/-- The inherited relation is used for a source-selected length test. Its
successful original reading determines both the syntax and each outgoing flow,
including when the test occurs after an earlier short-circuit operand. -/
noncomputable def reachedInherited (text : Source) (ctx : ParseContext) (initials : ArrayBindings.Initials)
    (tv : Expressions.ValidText text) (nv : Expressions.ValidNames text ctx.names) : ConditionGrammar text where
  read := fun facts p =>
    let result := readRelation text ctx p facts initials
    if h : p ≤ text.length + 1 ∧ result.after ≠ 0 then
      some (originalCondition (relation_sound text ctx p facts tv nv h.1 h.2).1.choose result)
    else none
  At := fun facts p r => ∃ c result, Predicate.RelationAt text ctx p facts c result initials ∧
    result.after ≠ 0 ∧ originalCondition c result = r
  recognizes := by
    intro facts p r bounded
    dsimp only
    constructor
    · intro read
      split at read
      · rename_i good
        cases read
        exact ⟨_, _, (relation_sound text ctx p facts tv nv good.1 good.2).1.choose_spec, good.2, rfl⟩
      · contradiction
    · rintro ⟨c, result, original, nz, rfl⟩
      have equation := relation_complete original
      have good := And.intro bounded (equation ▸ nz)
      split
      · rename_i allowed
        rw [relation_unique (relation_sound text ctx p facts tv nv allowed.1 allowed.2).1.choose_spec original, equation]
      · contradiction
  bounds := by
    rintro facts p r bounded ⟨c, result, original, nz, rfl⟩
    rw [← relation_complete original] at nz ⊢
    exact ⟨Native.relation_progress text ctx p facts tv nv bounded nz, (relation_sound text ctx p facts tv nv bounded nz).2⟩

theorem reachedInherited_valid {file : OriginalFile} {ctx : ParseContext} {initials tv nv bodies}
    (normal : NamesNormal ctx.names)
    (base : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating)
    (arrays : ctx.ArraysReady file.prefixBytes) :
    (reachedInherited file.prefixBytes ctx initials tv nv).Valid ctx (fun f => ctx.flow f initials) bodies := by
  intro p facts r _ bounded compatible within source
  have span := (reachedInherited file.prefixBytes ctx initials tv nv).bounds bounded source
  obtain ⟨c, result, original, _, rfl⟩ := source
  have meaning := (relation_valid normal nv base arrays compatible within original).1
  exact ⟨span.1, span.2, PayloadFacts.atom rfl (inherited_condition_readable ctx c meaning.readable),
    original_relation_branches normal nv base arrays compatible within original _⟩

end Silver.ScalarFunctions.Occurrence.Mixed
