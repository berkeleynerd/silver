module

public import Silver.ScalarInitializerText
public import Silver.ComposeStringRuntimeBounds
public import Silver.ComposeStringBoundEquivalence

@[expose] public section

namespace Silver.ScalarFunctions.Initializers
open Compose Predicate Occurrence StringObjectBounds

/-- Written operands in order. Group boundaries affect the intermediate Ada
bounds while preserving the contributed byte sequence. -/
def TextTerm.leaves : TextTerm → List TextTerm
  | .concatenate left right => left.leaves ++ right.leaves
  | atom => [atom]

def TextTerm.leafBytes (store : TextStore) (evaluator : Evaluator) (state : State) (atom : TextTerm) : Source :=
  ((atom.evaluate store evaluator state).map TextValue.bytes).getD []

/-- Both stores have read the complete leaf. Shifted null bounds may differ;
a nonnull object keeps both endpoints in the actual and modeled readings. -/
def TextTerm.LeafBounds (actual model : TextStore) (evaluator : Evaluator) (state : State)
    (ceiling : Int) (atom : TextTerm) : Prop :=
  ∃ a b, atom.evaluate actual evaluator state = some a ∧ atom.evaluate model evaluator state = some b ∧
    a.bytes = b.bytes ∧ a.Valid ∧ b.Valid ∧ a.bounds.NullEquivalent b.bounds ∧ a.bounds.FirstBound ceiling

theorem TextTerm.leafBytes_eq {store evaluator state} (term : TextTerm) {bytes}
    (ran : term.evaluateBytes store evaluator state = some bytes) :
    term.leaves.flatMap (leafBytes store evaluator state) = bytes := by
  have atom (t : TextTerm) {value} (atLeaf : (t.evaluate store evaluator state).map TextValue.bytes = some value) :
      (t.leafBytes store evaluator state) = value := by
    simp only [leafBytes, atLeaf, Option.getD_some]
  induction term generalizing bytes with
  | concatenate left right ihl ihr =>
    obtain ⟨a, read, tail⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨b, next, same⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj same
    simp only [leaves, List.flatMap_append, ihl read, ihr next]
  | literal | reference | argument | image | slice | characterAt =>
    simpa only [leaves, List.flatMap_cons, List.flatMap_nil, List.append_nil] using atom _ ran

private theorem appendBound {left right : TextValue} {ceiling : Int}
    (validLeft : left.Valid) (validRight : right.Valid) (first : left.bounds.FirstBound ceiling)
    (endpoints : EndpointBound ceiling (left.bytes ++ right.bytes).length) :
    left.bounds.canConcatenate right.bounds = true := by
  cases null : left.bounds.isNull with
  | true => simp [Bounds.canConcatenate, null]
  | false =>
    obtain absent | upper := first
    · simp [null] at absent
    · have length := left.bounds.nonnull_length null
      have positive := validLeft.bounds.2.2.resolve_left (of_decide_eq_false null)
      have last := endpoints left.bounds.first positive upper
      simp only [List.length_append, validLeft.length, validRight.length, Int.natCast_add] at last
      simp only [Bounds.canConcatenate, null, Bool.false_or, decide_eq_true_eq]
      omega

private theorem combine {a b : TextValue} (one : a.Valid) (two : b.Valid)
    (safe : a.bounds.canConcatenate b.bounds = true) (room : (a.bytes ++ b.bytes).length ≤ maxSourceLength) :
    let v : TextValue := ⟨a.bytes ++ b.bytes, a.bounds.concatenate b.bounds⟩
    a.concatenate b = some v ∧ v.Valid := by
  refine ⟨by simp only [TextValue.concatenate, safe, decide_eq_true room, Bool.and_self, ↓reduceIte], ?_⟩
  refine ⟨fun byte found => (List.mem_append.mp found).elim (one.printable byte) (two.printable byte),
    ?_, Bounds.concatenate_valid _ _ one.bounds two.bounds safe⟩
  simp only [List.length_append, one.length, two.length, Bounds.concatenate_length]

/-- Every subtree evaluates with Ada's concatenation bounds, including all
proper intermediate results. The whole operand's length covers every
subtree, and the actual first index comes from its first nonnull leaf. -/
theorem TextTerm.groupBounds {actual model evaluator state ceiling} (term : TextTerm)
    (leavesAt : ∀ atom ∈ term.leaves, atom.LeafBounds actual model evaluator state ceiling)
    (room : (term.leaves.flatMap (leafBytes model evaluator state)).length ≤ maxSourceLength)
    (endpoints : EndpointBound ceiling (term.leaves.flatMap (leafBytes model evaluator state)).length) :
    ∃ a b, term.evaluate actual evaluator state = some a ∧ term.evaluate model evaluator state = some b ∧
      a.bytes = term.leaves.flatMap (leafBytes model evaluator state) ∧ b.bytes = a.bytes ∧
      a.Valid ∧ b.Valid ∧ a.bounds.NullEquivalent b.bounds ∧ a.bounds.FirstBound ceiling := by
  have atom (t : TextTerm) (single : t.leaves = [t])
      (atLeaf : ∀ q ∈ t.leaves, q.LeafBounds actual model evaluator state ceiling) :
      ∃ a b, t.evaluate actual evaluator state = some a ∧ t.evaluate model evaluator state = some b ∧
        a.bytes = t.leaves.flatMap (leafBytes model evaluator state) ∧ b.bytes = a.bytes ∧
        a.Valid ∧ b.Valid ∧ a.bounds.NullEquivalent b.bounds ∧ a.bounds.FirstBound ceiling := by
    obtain ⟨a, b, x, y, same, av, bv, eq, first⟩ := atLeaf t (single ▸ List.mem_singleton_self _)
    refine ⟨a, b, x, y, ?_, same.symm, av, bv, eq, first⟩
    simp only [single, List.flatMap_cons, List.flatMap_nil, List.append_nil, leafBytes, y, Option.map_some, Option.getD_some]
    exact same
  induction term with
  | literal | reference | argument | image | slice | characterAt => exact atom _ rfl leavesAt
  | concatenate left right ihl ihr =>
    simp only [leaves, List.flatMap_append, List.length_append] at room endpoints ⊢
    obtain ⟨a, m, readA, readM, bytesA, bytesM, av, mv, eqA, firstA⟩ :=
      ihl (fun item found => leavesAt item (List.mem_append_left _ found)) (by omega) (endpoints.mono (by omega))
    obtain ⟨b, n, readB, readN, bytesB, bytesN, bv, nv, eqB, firstB⟩ :=
      ihr (fun item found => leavesAt item (List.mem_append_right _ found)) (by omega) (endpoints.mono (by omega))
    have fits : (a.bytes ++ b.bytes).length ≤ maxSourceLength := by simpa only [List.length_append, bytesA, bytesB] using room
    have bounded : EndpointBound ceiling (a.bytes ++ b.bytes).length := by simpa only [List.length_append, bytesA, bytesB] using endpoints
    have safe := appendBound av bv firstA bounded
    obtain ⟨out, valid⟩ := combine av bv safe fits
    obtain ⟨other, validOther⟩ := combine mv nv ((eqA.canConcatenate_eq eqB).symm.trans safe)
      (by simpa only [bytesM, bytesN] using fits)
    refine ⟨_, _, ?_, ?_, by simp only [bytesA, bytesB], by simp only [bytesM, bytesN],
      valid, validOther, eqA.concatenate eqB safe, Bounds.concatenate_firstBound _ _ _ firstA firstB⟩
    · simpa only [evaluate, readA, readB, Bind.bind, Option.bind] using out
    · simpa only [evaluate, readM, readN, Bind.bind, Option.bind] using other

end Silver.ScalarFunctions.Initializers
