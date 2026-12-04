module

public import Silver.ScalarCallReachedComparisons

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Compose Compose.Expressions

/-- The native primary tries the predefined validity call only after the
object, array component and visible user-call alternatives have failed. -/
def validityAfter (text : Source) (ctx : ParseContext) (p : Nat) : Nat :=
  callAfter text ctx.names p .validity ctx.scalarNames ctx.arrayTable (ctx.validityHidden text)
    ctx.booleanNames ctx.contextFirst ctx.packageFirst ctx.packageAfter

def validityReading (facts : ActiveFlow) (after : Nat) : ConditionReading :=
  ⟨inheritedCondition after .inputValid, {facts with path := facts.path.assumeValid}, {facts with path := facts.path.assumeInvalid}⟩

def validityPrimary (text : Source) (ctx : ParseContext) : ConditionGrammar text where
  read := fun facts p => if p ≠ 0 ∧ ctx.hasArguments = true ∧ validityAfter text ctx p ≠ 0 then
    some (validityReading facts (validityAfter text ctx p)) else none
  At := fun facts p r => p ≠ 0 ∧ ctx.hasArguments = true ∧ validityAfter text ctx p ≠ 0 ∧
    validityReading facts (validityAfter text ctx p) = r
  recognizes := by
    intro facts p r _
    split
    · rename_i yes; simp [yes.1, yes.2.1, yes.2.2]
    · rename_i no
      constructor
      · intro impossible; contradiction
      · rintro ⟨nz, args, yes, _⟩
        exact False.elim (no ⟨nz, args, yes⟩)
  bounds := by
    rintro facts p r bounded ⟨_, _, nonzero, rfl⟩
    exact ⟨model_callAfter_advances text ctx.names p .validity bounded nonzero,
      model_callAfter_valid text ctx.names p .validity bounded (ctx.validityHidden text)
        ctx.booleanNames ctx.contextFirst ctx.packageFirst ctx.packageAfter⟩

theorem validityPrimary_valid {file : OriginalFile} {ctx : ParseContext} {model : ActiveFlow → Flow} {bodies}
    (path : ∀ facts, (model facts).path = facts.path)
    (update : ∀ (facts : ActiveFlow) value, model {facts with path := value} = {model facts with path := value}) :
    (validityPrimary file.prefixBytes ctx).Valid ctx model bodies := by
  intro p facts r _ bounded compatible within source
  have extent := (validityPrimary file.prefixBytes ctx).bounds bounded source
  obtain ⟨_, arguments, _, rfl⟩ := source
  refine ⟨extent.1, extent.2, PayloadFacts.atom rfl arguments, ?_, ?_, ?_⟩
  · change some (Condition.refine (callerAt ctx).shape (callerAt ctx).analysis .inputValid (model facts)) = _
    apply congrArg some
    funext truth
    cases truth
    · change {model facts with path := (model facts).path.assumeInvalid} = model {facts with path := facts.path.assumeInvalid}
      exact (congrArg (fun q : PathFacts.Context => {model facts with path := q.assumeInvalid}) (path facts)).trans (update facts _).symm
    · change {model facts with path := (model facts).path.assumeValid} = model {facts with path := facts.path.assumeValid}
      exact (congrArg (fun q : PathFacts.Context => {model facts with path := q.assumeValid}) (path facts)).trans (update facts _).symm
  · intro truth; cases truth <;> exact ⟨compatible.count, compatible.immutable⟩
  · intro truth; cases truth
    · exact PathFacts.Context.assumeInvalid_bounded _
    · exact PathFacts.Context.assumeValid_bounded within

theorem ConditionGrammar.absent {text : Source} (g : ConditionGrammar text) (f : ActiveFlow) {p}
    (bounded : p ≤ text.length + 1) : g.read f p = none ↔ ¬∃ r, g.At f p r := by
  constructor
  · rintro absent ⟨r, original⟩
    have found := (g.recognizes bounded).mpr original
    rw [absent] at found
    contradiction
  · intro noneAt
    cases found : g.read f p with
    | none => rfl
    | some r => exact False.elim (noneAt ⟨r, (g.recognizes bounded).mp found⟩)

def ConditionGrammar.fallback {text : Source} (a b : ConditionGrammar text) : ConditionGrammar text where
  read := fun f p => match a.read f p with | some r => some r | none => b.read f p
  At := fun f p r => a.At f p r ∨ ((¬∃ v, a.At f p v) ∧ b.At f p r)
  recognizes := by
    intro f p r bounded
    cases found : a.read f p with
    | none =>
      have empty := (a.absent f bounded).mp found
      constructor
      · intro read
        exact Or.inr ⟨empty, (b.recognizes bounded).mp read⟩
      · rintro (first | ⟨_, second⟩)
        · exact False.elim (empty ⟨r, first⟩)
        · exact (b.recognizes bounded).mpr second
    | some v =>
      have present := (a.recognizes bounded).mp found
      constructor
      · rintro ⟨⟩; exact Or.inl present
      · rintro (first | ⟨absent, _⟩)
        · exact found.symm.trans ((a.recognizes bounded).mpr first)
        · exact False.elim (absent ⟨v, present⟩)
  bounds := by
    intro f p v bound source
    rcases source with first | ⟨_, second⟩
    · exact a.bounds bound first
    · exact b.bounds bound second

theorem ConditionGrammar.fallback_valid {file : OriginalFile} {a b : ConditionGrammar file.prefixBytes} {ctx model bodies}
    (first : a.Valid ctx model bodies) (second : b.Valid ctx model bodies) : (a.fallback b).Valid ctx model bodies := by
  intro p f r start bounded compatible within source
  rcases source with x | ⟨_, y⟩
  · exact first start bounded compatible within x
  · exact second start bounded compatible within y

end Silver.ScalarFunctions.Occurrence.Mixed
