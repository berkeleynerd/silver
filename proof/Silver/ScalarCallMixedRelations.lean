module

public import Silver.ScalarCallMixedTerminals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed

structure RelationPolicy (α : Type) where
  single : Option (α → BooleanOperand)
  compare : Predicate.Comparison → Option (α → α → BooleanOperand)

def integerRelation : RelationPolicy IntegerOperand :=
  ⟨none, fun op => some (.scalarCompare op.toInteger)⟩

def booleanRelation : RelationPolicy BooleanOperand :=
  ⟨some id, fun op => match op with
    | .eq => some (.eager (.compare false))
    | .ne => some (.eager (.compare true))
    | _ => none⟩

inductive RelationAt {text : Source} (operand : Grammar text α) (policy : RelationPolicy α) (p : Nat) :
    Parsed BooleanOperand → Prop
  | single {left single} : operand.At p left → (¬ ∃ after op, (comparisons text).At left.after after op) →
      policy.single = some single → RelationAt operand policy p (left.unary single left.after)
  | compared {left after op right compare} : operand.At p left → (comparisons text).At left.after after op →
      policy.compare op = some compare → operand.At after right → RelationAt operand policy p (left.binary compare right)

def relations {text : Source} (operand : Grammar text α) (policy : RelationPolicy α) : Grammar text BooleanOperand where
  read := fun p => do
    let left ← operand.read p
    match (comparisons text).read left.after with
    | none => policy.single.map fun single => left.unary single left.after
    | some (after, op) => do
      let compare ← policy.compare op
      (operand.read after).map (left.binary compare)
  At := RelationAt operand policy
  recognizes := by
    intro p v bounded
    constructor
    · intro parsed
      obtain ⟨left, found, next⟩ := Option.bind_eq_some_iff.mp parsed
      have source := (operand.recognizes bounded).mp found
      have limit := (operand.bounds bounded source).2
      split at next
      · rename_i absent
        obtain ⟨single, selected, rfl⟩ := Option.map_eq_some_iff.mp next
        exact .single source (((comparisons text).absent_iff limit).mp absent) selected
      · rename_i after op token
        obtain ⟨compare, selected, next⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨right, second, rfl⟩ := Option.map_eq_some_iff.mp next
        have mark := ((comparisons text).recognizes limit).mp token
        have child := (operand.recognizes ((comparisons text).bounds limit mark).2).mp second
        exact .compared source mark selected child
    · intro original
      cases original with
      | single left absent selected =>
        have finish := (operand.bounds bounded left).2
        exact Option.bind_eq_some_iff.mpr ⟨_, (operand.recognizes bounded).mpr left, by
          simp only [((comparisons text).absent_iff finish).mpr absent, selected, Option.map_some]⟩
      | compared left mark selected right =>
        have finish := (operand.bounds bounded left).2
        have after := ((comparisons text).bounds finish mark).2
        exact Option.bind_eq_some_iff.mpr ⟨_, (operand.recognizes bounded).mpr left, by
          simp only [((comparisons text).recognizes finish).mpr mark, selected, Bind.bind, Option.bind,
            (operand.recognizes after).mpr right, Option.map_some]⟩
  bounds := by
    intro p v bounded source
    cases source with
    | single left _ _ => exact operand.bounds bounded left
    | compared left mark _ right =>
      have first := operand.bounds bounded left
      have sep := (comparisons text).bounds first.2 mark
      have last := operand.bounds sep.2 right
      exact ⟨Nat.lt_trans first.1 (Nat.lt_trans sep.1 last.1), last.2⟩

structure RelationPolicy.Original (policy : RelationPolicy α) (caller : Caller) (embed : α → ExpressionActual) : Prop where
  single : ∀ {make : α → BooleanOperand}, policy.single = some make → ∀ value,
    ((embed value).Readable caller → (make value).Readable caller) ∧
    (∀ key ∈ (make value).calls, key ∈ (embed value).calls)
  compare : ∀ {op} {make : α → α → BooleanOperand}, policy.compare op = some make → ∀ a b,
    ((embed a).Readable caller → (embed b).Readable caller → (make a b).Readable caller) ∧
    (∀ key ∈ (make a b).calls, key ∈ (embed a).calls ∨ key ∈ (embed b).calls)

theorem integerRelation_original (caller : Caller) : integerRelation.Original caller ExpressionActual.integer := by
  constructor
  · intro _ impossible; contradiction
  · intro op make selected a b
    cases selected
    exact ⟨fun _ _ => trivial, fun _ => List.mem_append.mp⟩

theorem booleanRelation_original (caller : Caller) : booleanRelation.Original caller ExpressionActual.boolean := by
  constructor
  · intro make selected v
    cases selected
    exact ⟨fun h => h, fun _ h => h⟩
  · intro op make selected a b
    cases op <;> cases selected <;> exact ⟨fun l r => ⟨l, r⟩, fun _ => List.mem_append.mp⟩

theorem relations_original {file : OriginalFile} {caller embed} {grammar : Grammar file.prefixBytes α} {policy : RelationPolicy α}
    (source : grammar.Original caller embed) (ops : policy.Original caller embed) :
    (relations grammar policy).Original caller ExpressionActual.boolean := by
  intro p v started bounded reading
  cases reading with
  | @single value _ left _ selected =>
    have witness := ops.single selected value.value.term
    exact unary_facts (source started bounded left) (Nat.le_refl _) (Nat.le_refl _) witness.1 witness.2
  | @compared lhs _ _ rhs _ left token selected right =>
    have extent := grammar.bounds bounded left
    have gap := (comparisons file.prefixBytes).bounds extent.2 token
    have last := grammar.bounds gap.2 right
    have witness := ops.compare selected lhs.value.term rhs.value.term
    exact binary_facts (source started bounded left) (source (by omega) gap.2 right)
      (Nat.le_of_lt extent.1) (Nat.le_of_lt gap.1) (Nat.le_of_lt last.1) witness.1 witness.2

theorem relations_include {text : Source} {a b : Grammar text α} {policy : RelationPolicy α} {lower}
    (child : a.IncludesFrom b lower) : (relations a policy).IncludesFrom (relations b policy) lower := by
  intro p v started bounded original
  cases original with
  | single left absent selected => exact .single (child started bounded left) absent selected
  | compared left token selected right =>
    have extent := a.bounds bounded left
    have gap := (comparisons text).bounds extent.2 token
    exact .compared (child started bounded left) token selected (child (by omega) gap.2 right)

end Silver.ScalarFunctions.Occurrence.Mixed
