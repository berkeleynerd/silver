module

public import Silver.ScalarOutputTextReaderMeaning
public import Silver.ScalarOutputCharacterAtom
public import Silver.ScalarOutputValueAtom

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText
open Compose Predicate ScalarReadEffects ScalarExpression.Native

/-- Integer callees are compared only at bounded source cursors in the
remaining suffix. The reference return law is the ordinary advancing native
result contract, including rejection. -/
def IntegerSuffix (text : Source) (lower : Nat) (actual reference : Nat → FullResult) : Prop :=
  ∀ q, lower ≤ q → q ≤ text.length + 1 → actual q = reference q

def IntegerAdvances (text : Source) (lower : Nat) (read : Nat → FullResult) : Prop :=
  ∀ q, lower ≤ q → q ≤ text.length + 1 →
    (read q).after = 0 ∨ (q < (read q).after ∧ (read q).after ≤ text.length + 1)

theorem ImageAtom.read_suffix (text : Source) (ctx : ParseContext) (p lower : Nat)
    (actual reference : Nat → FullResult) (past : lower ≤ p)
    (same : IntegerSuffix text lower actual reference) :
    ImageAtom.read text ctx p actual = ImageAtom.read text ctx p reference := by
  unfold ImageAtom.read
  dsimp only
  split
  · rfl
  · rename_i allowed
    have clear : ImageAtom.guards.any (ImageAtom.Guard.test text ctx p (ImageAtom.readPrefix text p)) = false :=
      Bool.eq_false_iff.mpr allowed
    have parsedPrefix := (ImageAtom.prefix_iff text ctx p (ImageAtom.readPrefix text p).start).mpr ⟨clear, rfl⟩
    have bounded : (ImageAtom.readPrefix text p).start ≤ text.length + 1 :=
      fixedAfter_result_bound text (ImageAtom.readPrefix text p).attributeAfter "(" false (by decide)
    rw [same _ (Nat.le_trans past (Nat.le_of_lt parsedPrefix.advance)) bounded]

theorem IndexedAtom.read_suffix (text : Source) (ctx : ParseContext) (p lower : Nat) (element : Bool)
    (actual reference : Nat → FullResult) (past : lower ≤ p)
    (same : IntegerSuffix text lower actual reference) (advances : IntegerAdvances text lower reference) :
    IndexedAtom.read text ctx p element actual = IndexedAtom.read text ctx p element reference := by
  unfold IndexedAtom.read
  dsimp only
  split
  · rfl
  · rename_i allowed
    have clear : IndexedAtom.tests.any (IndexedAtom.Test.eval text ctx p (IndexedAtom.headAt text ctx p) element) = false :=
      Bool.eq_false_iff.mpr allowed
    have after : p < (IndexedAtom.headAt text ctx p).start := by
      simp only [IndexedAtom.tests, List.any_cons, List.any_nil, Bool.or_false,
        Bool.or_eq_false_iff, IndexedAtom.Test.eval, decide_eq_false_iff_not] at clear
      exact Nat.lt_of_not_ge clear.2.2.2.2.1
    have bounded : (IndexedAtom.headAt text ctx p).start ≤ text.length + 1 :=
      fixedAfter_result_bound text (IndexedAtom.headAt text ctx p).after "(" false (by decide)
    have atStart := Nat.le_trans past (Nat.le_of_lt after)
    rw [same _ atStart bounded]
    split
    · rfl
    · rename_i live
      split
      · rfl
      · split
        · rfl
        · rename_i mark
          have positive : (reference (IndexedAtom.headAt text ctx p).start).after ≠ 0 := fun h => live (Or.inl h)
          have step := (advances _ atStart bounded).resolve_left positive
          have forward := Expressions.model_fixed_advances text (reference (IndexedAtom.headAt text ctx p).start).after
            ".." false step.2 (by decide) mark
          have limit := fixedAfter_result_bound text (reference (IndexedAtom.headAt text ctx p).start).after ".." false (by decide)
          rw [same _ (by omega) limit]

theorem ValueAtom.read_suffix (text : Source) (ctx : ParseContext) (p lower : Nat)
    (actual reference : Nat → FullResult) (past : lower ≤ p)
    (same : IntegerSuffix text lower actual reference) (advances : IntegerAdvances text lower reference) :
    ValueAtom.read text ctx p actual = ValueAtom.read text ctx p reference := by
  unfold ValueAtom.read
  dsimp only
  split
  · rfl
  · exact IndexedAtom.read_suffix text ctx p lower false actual reference past same advances
  · rfl
  · exact ImageAtom.read_suffix text ctx p lower actual reference past same

namespace WorkerSource

/-- Use the selected native step/return contracts to replace only operands in
the remaining source suffix. Failed and complete native states remain covered. -/
theorem Equations.tail_suffix {calls : Calls} {text : Source} {elaborating : Bool}
    {read reference : Nat → Atom} {lower : Nat}
    (equations : Equations calls text elaborating read) (returns : Returns calls text)
    (same : ∀ q, lower ≤ q → q ≤ text.length + 1 → read q = reference q)
    (state : Scan) (valid : StateDomain text state) (past : lower ≤ state.position) :
    calls.tail state = NativeText.tail text elaborating reference state := by
  have nextValid := returns.step state valid
  have progress := returns.progress state valid
  have bounded : (calls.step state).position ≤ text.length + 1 := nextValid.1.base.1
  have stepEq : calls.step state = NativeText.step text elaborating reference state := by
    rw [equations.step_eq valid]
    simp only [NativeText.step, same state.position past valid.1.base.1]
  have modelBound : (NativeText.step text elaborating reference state).position ≤ text.length + 1 := stepEq ▸ bounded
  have modelProgress : (NativeText.step text elaborating reference state).position = 0 ∨
      (NativeText.step text elaborating reference state).complete = true ∨
      state.position < (NativeText.step text elaborating reference state).position := stepEq ▸ progress
  rw [equations.tail state valid, tail_unfold_of_progress text elaborating reference state modelBound modelProgress, ← stepEq]
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · rfl
  next active unfinished =>
    have advancing : state.position < (calls.step state).position := by rcases progress with h | h | h <;> simp_all
    exact equations.tail_suffix returns same (calls.step state) nextValid (Nat.le_trans past (Nat.le_of_lt advancing))
termination_by text.length + 1 - state.position
decreasing_by
  exact step_rank text state (calls.step state) bounded progress (by assumption)
    (Bool.eq_false_iff.mpr (by assumption))

theorem Equations.expression_suffix {calls : Calls} {text : Source} {elaborating : Bool}
    {read reference : Nat → Atom} (equations : Equations calls text elaborating read) (returns : Returns calls text)
    (p : Nat) (within : p ≤ text.length + 1)
    (same : ∀ q, p ≤ q → q ≤ text.length + 1 → read q = reference q) :
    calls.expression p = NativeText.expression text elaborating reference p := by
  rw [equations.expression p within,
    equations.tail_suffix returns same (seed p) ⟨seed_valid text p within, noReads_canonical⟩ (Nat.le_refl _)]
  rfl

end WorkerSource
end Silver.ScalarFunctions.Occurrence.Mixed.NativeText
