module

public import Silver.ScalarCallReachedBooleanLeaves

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate
open ScalarExpression (symbol symbol_bounds SymbolAt symbolAt_iff)

def ConditionReading.grouped (r : ConditionReading) (after : Nat) : ConditionReading :=
  ⟨r.original.unary .grouped after, r.whenTrue, r.whenFalse⟩

def ConditionReading.negated (r : ConditionReading) : ConditionReading :=
  ⟨r.original.unary .negated r.original.after, r.whenFalse, r.whenTrue⟩

theorem ConditionReading.Valid.grouped {file ctx model bodies start inner facts r close}
    (valid : ConditionReading.Valid file ctx model bodies inner facts r)
    (opened : start ≤ inner) (closed : r.original.after < close) (bound : close ≤ file.prefixBytes.length + 1) :
    (r.grouped close).Valid file ctx model bodies start facts := by
  refine ⟨by have := valid.progress; change start < close; omega, bound, ?_, ?_⟩
  · exact unary_facts valid.source opened (Nat.le_of_lt closed) (fun h => h) (fun _ h => h)
  · exact ⟨valid.branches.checked, valid.branches.compatible, valid.branches.bounded⟩

theorem ConditionReading.Valid.negated {file ctx model bodies start inner facts r}
    (valid : ConditionReading.Valid file ctx model bodies inner facts r) (afterNot : start < inner) :
    r.negated.Valid file ctx model bodies start facts := by
  refine ⟨Nat.lt_trans afterNot valid.progress, valid.bounded, ?_, ?_⟩
  · exact unary_facts valid.source (Nat.le_of_lt afterNot) (Nat.le_refl _) (fun h => h) (fun _ h => h)
  · constructor
    · change (r.original.value.term.analyze (callerAt ctx)
        (checkAt (expressionActualOps (callerAt ctx)) r.original.value.entries bodies) (model facts)).map (fun flows truth => flows (!truth)) =
        some (outcomeFlows model r.negated.result)
      rw [valid.branches.checked]
      apply congrArg some
      funext truth
      cases truth <;> rfl
    · intro truth
      cases truth
      · exact valid.branches.compatible true
      · exact valid.branches.compatible false
    · intro truth
      cases truth
      · exact valid.branches.bounded true
      · exact valid.branches.bounded false

inductive ConditionGroupAt {text : Source} (leaf child : ConditionGrammar text) (facts : ActiveFlow) (p : Nat) :
    ConditionReading → Prop where
  | atom {r} : (¬ ∃ after, SymbolAt text p 40 after) → leaf.At facts p r → ConditionGroupAt leaf child facts p r
  | group {opened r closed} : SymbolAt text p 40 opened → child.At facts opened r → SymbolAt text r.original.after 41 closed →
      ConditionGroupAt leaf child facts p (r.grouped closed)

def conditionGroups {text : Source} (leaf child : ConditionGrammar text) : ConditionGrammar text where
  read := fun facts p =>
    let opened := symbol text p 40
    if opened = 0 then leaf.read facts p else do
      let r ← child.read facts opened
      let closed := symbol text r.original.after 41
      if closed = 0 then none else some (r.grouped closed)
  At := ConditionGroupAt leaf child
  recognizes := by
    intro facts p r bounded
    dsimp only
    constructor
    · intro read
      split at read
      · exact .atom (ScalarExpression.Precedence.symbol_absent.mp (by assumption)) ((leaf.recognizes bounded).mp read)
      · rename_i opened
        obtain ⟨v, inside, finish⟩ := Option.bind_eq_some_iff.mp read
        split at finish
        · contradiction
        · cases finish
          exact .group (symbolAt_iff.mpr ⟨rfl, opened⟩) ((child.recognizes (symbol_bounds bounded opened).2).mp inside)
            (symbolAt_iff.mpr ⟨rfl, by assumption⟩)
    · intro source
      cases source with
      | atom absent found => simp only [ScalarExpression.Precedence.symbol_absent.mpr absent, ↓reduceIte, (leaf.recognizes bounded).mpr found]
      | group op found cl =>
          obtain ⟨opened, present⟩ := symbolAt_iff.mp op
          obtain ⟨closed, closePresent⟩ := symbolAt_iff.mp cl
          simp only [opened, present, ↓reduceIte, (child.recognizes (symbol_extent bounded op).2).mpr found,
            Bind.bind, Option.bind, closed, closePresent]
  bounds := by
    intro facts p r bounded source
    cases source with
    | atom _ found => exact leaf.bounds bounded found
    | group op found cl =>
        have first := symbol_extent bounded op
        have inner := child.bounds first.2 found
        have last := symbol_extent inner.2 cl
        exact ⟨Nat.lt_trans first.1 (Nat.lt_trans inner.1 last.1), last.2⟩

theorem conditionGroups_valid {file : OriginalFile} {ctx model bodies} {leaf child : ConditionGrammar file.prefixBytes}
    (leaves : leaf.Valid ctx model bodies) (nested : child.Valid ctx model bodies) :
    (conditionGroups leaf child).Valid ctx model bodies := by
  intro p facts r started bounded compatible within source
  cases source with
  | atom _ found => exact leaves started bounded compatible within found
  | group op found cl =>
      have first := symbol_extent bounded op
      have inner := nested (Nat.le_trans started (Nat.le_of_lt first.1)) first.2 compatible within found
      have last := symbol_extent inner.bounded cl
      exact inner.grouped (Nat.le_of_lt first.1) last.1 last.2

inductive ConditionFactorAt {text : Source} (primary : ConditionGrammar text) (facts : ActiveFlow) (p : Nat) :
    ConditionReading → Prop where
  | primary {r} : (¬ ∃ after op, (notToken text).At p after op) → primary.At facts p r → ConditionFactorAt primary facts p r
  | negated {after r} : (notToken text).At p after () → primary.At facts after r → ConditionFactorAt primary facts p r.negated

def conditionFactors {text : Source} (primary : ConditionGrammar text) : ConditionGrammar text where
  read := fun facts p => match (notToken text).read p with
    | none => primary.read facts p
    | some (after, ()) => (primary.read facts after).map ConditionReading.negated
  At := ConditionFactorAt primary
  recognizes := by
    intro facts p r bounded
    constructor
    · intro found
      split at found
      · exact .primary (((notToken text).absent_iff bounded).mp (by assumption)) ((primary.recognizes bounded).mp found)
      · rename_i after mark
        obtain ⟨v, child, rfl⟩ := Option.map_eq_some_iff.mp found
        have token := ((notToken text).recognizes bounded).mp mark
        exact .negated token ((primary.recognizes ((notToken text).bounds bounded token).2).mp child)
    · intro source
      cases source with
      | primary absent child => simp only [((notToken text).absent_iff bounded).mpr absent, (primary.recognizes bounded).mpr child]
      | negated token child =>
          simp only [((notToken text).recognizes bounded).mpr token, (primary.recognizes ((notToken text).bounds bounded token).2).mpr child,
            Option.map_some]
  bounds := by
    intro facts p r bounded source
    cases source with
    | primary _ child => exact primary.bounds bounded child
    | negated token child =>
        have mark := (notToken text).bounds bounded token
        have inner := primary.bounds mark.2 child
        exact ⟨Nat.lt_trans mark.1 inner.1, inner.2⟩

theorem conditionFactors_valid {file : OriginalFile} {ctx model bodies} {primary : ConditionGrammar file.prefixBytes}
    (valid : primary.Valid ctx model bodies) : (conditionFactors primary).Valid ctx model bodies := by
  intro p facts r started bounded compatible within original
  cases original with
  | primary _ child => exact valid started bounded compatible within child
  | negated token child =>
      have mark := (notToken file.prefixBytes).bounds bounded token
      exact (valid (Nat.le_trans started (Nat.le_of_lt mark.1)) mark.2 compatible within child).negated mark.1

end Silver.ScalarFunctions.Occurrence.Mixed
