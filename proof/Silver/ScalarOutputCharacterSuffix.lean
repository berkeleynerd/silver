module

public import Silver.ScalarOutputTextSuffix

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.NativeText
open Compose Predicate ScalarReadEffects ScalarExpression.Native

theorem CharacterAtom.read_suffix (text : Source) (ctx : ParseContext) (p lower : Nat)
    (actual reference : Nat → FullResult) (past : lower ≤ p) (bound : p ≤ text.length + 1)
    (same : IntegerSuffix text lower actual reference) (advances : IntegerAdvances text lower reference) :
    CharacterAtom.read text ctx actual p = CharacterAtom.read text ctx reference p := by
  rw [CharacterAtom.read_step text ctx actual p bound, CharacterAtom.read_step text ctx reference p bound]
  split
  · rename_i opening
    have step := Expressions.model_fixed_advances text p "(" false bound (by decide) opening
    have limit := fixedAfter_result_bound text p "(" false (by decide)
    exact congrArg (CharacterAtom.close text)
      (CharacterAtom.read_suffix text ctx _ lower actual reference (Nat.le_trans past (Nat.le_of_lt step)) limit same advances)
  · unfold CharacterAtom.leaf
    dsimp only
    split
    · rfl
    split
    · rfl
    exact IndexedAtom.read_suffix text ctx p lower true actual reference past same advances
termination_by text.length + 1 - p
decreasing_by omega

end Silver.ScalarFunctions.Occurrence.Mixed.NativeText
