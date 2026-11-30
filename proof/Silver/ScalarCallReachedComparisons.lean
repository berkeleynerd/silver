module

public import Silver.ScalarCallReachedGroups

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate

def booleanDifference : Comparison → Option Bool
  | .eq => some false
  | .ne => some true
  | _ => none

def ConditionReading.comparison (left right : ConditionReading) (different : Bool) (facts : ActiveFlow) : ConditionReading :=
  ⟨left.original.binary (.eager (.compare different)) right.original, facts, facts⟩

/-- An equality checks both Boolean factors at the same incoming flow. The
result carries the union of their original occurrence tables and gives no
additional fact on either outcome. -/
theorem ConditionReading.Valid.comparison {file : OriginalFile} {ctx : ParseContext} {model : ActiveFlow → Flow}
    {bodies start next facts} {left right : ConditionReading} (different : Bool)
    (l : left.Valid file ctx model bodies start facts) (r : right.Valid file ctx model bodies next facts)
    (apart : left.original.after ≤ next) (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (bounded : facts.path.Bounded) : (left.comparison right different facts).Valid file ctx model bodies start facts := by
  obtain ⟨a, b⟩ := l.pair_branches r apart
  refine ⟨Nat.lt_trans l.progress (Nat.lt_of_le_of_lt apart r.progress), r.bounded, ?_, ?_⟩
  · exact binary_facts l.source r.source (Nat.le_of_lt l.progress) apart (Nat.le_of_lt r.progress) (fun x y => ⟨x, y⟩) (fun _ => List.mem_append.mp)
  · constructor
    · let checker := checkAt (expressionActualOps (callerAt ctx)) (left.original.value.entries ++ right.original.value.entries) bodies
      change ((left.original.value.term.analyze (callerAt ctx) checker (model facts)).bind fun _ =>
        (right.original.value.term.analyze (callerAt ctx) checker (model facts)).map fun _ _ => model facts) = _
      rw [a.checked, Option.bind_some, b.checked]
      apply congrArg some
      funext truth
      cases truth <;> rfl
    · intro truth; cases truth <;> exact compatible
    · intro truth; cases truth <;> exact bounded

inductive ConditionComparisonAt {text : Source} (factor : ConditionGrammar text) (facts : ActiveFlow) (p : Nat) :
    ConditionReading → Prop where
  | single {left} : factor.At facts p left → (¬ ∃ after op, (comparisons text).At left.original.after after op) →
      ConditionComparisonAt factor facts p left
  | compared {left after op different right} : factor.At facts p left → (comparisons text).At left.original.after after op →
      booleanDifference op = some different → factor.At facts after right →
      ConditionComparisonAt factor facts p (left.comparison right different facts)

def conditionComparisons {text : Source} (factor : ConditionGrammar text) : ConditionGrammar text where
  read := fun facts p => do
    let left ← factor.read facts p
    match (comparisons text).read left.original.after with
    | none => some left
    | some (after, op) => do
      let different ← booleanDifference op
      (factor.read facts after).map fun right => left.comparison right different facts
  At := ConditionComparisonAt factor
  recognizes := by
    intro facts p value bounded
    constructor
    · intro found
      obtain ⟨left, first, rest⟩ := Option.bind_eq_some_iff.mp found
      have original := (factor.recognizes bounded).mp first
      have limit := (factor.bounds bounded original).2
      split at rest
      · cases rest
        exact .single original (((comparisons text).absent_iff limit).mp (by assumption))
      · rename_i after op spelling
        obtain ⟨different, selected, rest⟩ := Option.bind_eq_some_iff.mp rest
        obtain ⟨right, second, rfl⟩ := Option.map_eq_some_iff.mp rest
        have token := ((comparisons text).recognizes limit).mp spelling
        exact .compared original token selected ((factor.recognizes ((comparisons text).bounds limit token).2).mp second)
    · intro source
      cases source with
      | single left absent =>
        have finish := (factor.bounds bounded left).2
        exact Option.bind_eq_some_iff.mpr ⟨_, (factor.recognizes bounded).mpr left, by
          simp only [((comparisons text).absent_iff finish).mpr absent]⟩
      | compared left token selected right =>
        have finish := (factor.bounds bounded left).2
        have after := ((comparisons text).bounds finish token).2
        exact Option.bind_eq_some_iff.mpr ⟨_, (factor.recognizes bounded).mpr left, by
          simp only [((comparisons text).recognizes finish).mpr token, selected, Bind.bind, Option.bind,
            (factor.recognizes after).mpr right, Option.map_some]⟩
  bounds := by
    intro facts p r bounded source
    cases source with
    | single left _ => exact factor.bounds bounded left
    | compared left token _ right =>
      have first := factor.bounds bounded left
      have separator := (comparisons text).bounds first.2 token
      have last := factor.bounds separator.2 right
      exact ⟨Nat.lt_trans first.1 (Nat.lt_trans separator.1 last.1), last.2⟩

theorem conditionComparisons_valid {file : OriginalFile} {ctx model bodies} {factor : ConditionGrammar file.prefixBytes}
    (valid : factor.Valid ctx model bodies) : (conditionComparisons factor).Valid ctx model bodies := by
  intro p facts r started bounded compatible within original
  cases original with
  | single left _ => exact valid started bounded compatible within left
  | compared left token _ right =>
    have first := valid started bounded compatible within left
    have separator := (comparisons file.prefixBytes).bounds first.bounded token
    have second := valid (Nat.le_trans started (Nat.le_of_lt (Nat.lt_trans first.progress separator.1)))
      separator.2 compatible within right
    exact first.comparison _ second (Nat.le_of_lt separator.1) compatible within

end Silver.ScalarFunctions.Occurrence.Mixed
