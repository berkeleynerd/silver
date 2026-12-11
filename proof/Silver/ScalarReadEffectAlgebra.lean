module

public import Silver.ScalarReadEffects

@[expose] public section

namespace Silver.ScalarReadEffects
open PackageBindings

def ReadEffect.Canonical (effect : ReadEffect) : Prop := effect.stateReads.length = maxStates ∧
  effect.directCallees.length = maxRoutines

@[simp] theorem noReads_canonical : noReads.Canonical := by simp [ReadEffect.Canonical, noReads, emptyStateSet]
@[simp] theorem validityRead_canonical : validityRead.Canonical := noReads_canonical
@[simp] theorem unionReads_canonical (a b : ReadEffect) : (unionReads a b).Canonical := by
  simp [ReadEffect.Canonical, unionReads, stateUnion, unionCallees]

/-- Equality includes the entire allocated native mask, including inactive bits. -/
theorem effect_ext {a b : ReadEffect} (ac : a.Canonical) (bc : b.Canonical)
    (bits : ∀ slot, 0 < slot → slot ≤ maxStates → a.stateReads.get slot = b.stateReads.get slot)
    (callees : ∀ slot, 0 < slot → slot ≤ maxRoutines →
      RoutineSet.get a.directCallees slot = RoutineSet.get b.directCallees slot)
    (watched : a.watchedObject = b.watchedObject) (queried : a.queriesValidity = b.queriesValidity) : a = b := by
  have masks : a.stateReads = b.stateReads := by
    apply List.ext_getElem
    · exact ac.1.trans bc.1.symm
    · intro index leftBound rightBound
      have bounded : index + 1 ≤ maxStates := by have length := ac.1; omega
      have same := bits (index + 1) (by omega) bounded
      simpa only [StateSet.get, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem leftBound, List.getElem?_eq_getElem rightBound, Option.getD_some] using same
  have calls : a.directCallees = b.directCallees := by
    apply List.ext_getElem
    · exact ac.2.trans bc.2.symm
    · intro index leftBound rightBound
      have bounded : index + 1 ≤ maxRoutines := by have length := ac.2; omega
      have same := callees (index + 1) (by omega) bounded
      simpa only [RoutineSet.get, Nat.add_sub_cancel, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem leftBound, List.getElem?_eq_getElem rightBound, Option.getD_some] using same
  cases a; cases b
  simp_all

theorem noReads_bit (slot : Nat) (positive : 0 < slot) (bounded : slot ≤ maxStates) :
    noReads.stateReads.get slot = false := by
  have inside : slot - 1 < maxStates := by omega
  simp [noReads, emptyStateSet, StateSet.get, List.getD_eq_getElem?_getD, inside]

theorem unionReads_assoc (a b c : ReadEffect) :
    unionReads (unionReads a b) c = unionReads a (unionReads b c) := by
  apply effect_ext (unionReads_canonical ..) (unionReads_canonical ..)
  · intro slot positive bounded
    simp only [unionReads_bit _ _ slot positive bounded, Bool.or_assoc]
  · intro slot positive bounded
    simp only [unionReads_callee_bit _ _ slot positive bounded, Bool.or_assoc]
  · exact Bool.or_assoc ..
  · exact Bool.or_assoc ..

theorem unionReads_comm (a b : ReadEffect) : unionReads a b = unionReads b a := by
  apply effect_ext (unionReads_canonical ..) (unionReads_canonical ..)
  · intro slot positive bounded
    simp only [unionReads_bit _ _ slot positive bounded, Bool.or_comm]
  · intro slot positive bounded
    simp only [unionReads_callee_bit _ _ slot positive bounded, Bool.or_comm]
  · exact Bool.or_comm ..
  · exact Bool.or_comm ..

theorem unionReads_empty_right (a : ReadEffect) (canonical : a.Canonical) : unionReads a noReads = a := by
  apply effect_ext (unionReads_canonical ..) canonical
  · intro slot positive bounded
    simp only [unionReads_bit _ _ slot positive bounded, noReads_bit slot positive bounded, Bool.or_false]
  · intro slot positive bounded
    simp only [unionReads_callee_bit _ _ slot positive bounded, noReads, emptyRoutineSet_bit slot positive bounded,
      Bool.or_false]
  · exact Bool.or_false _
  · exact Bool.or_false _

theorem unionReads_empty_left (a : ReadEffect) (canonical : a.Canonical) : unionReads noReads a = a := by
  rw [unionReads_comm, unionReads_empty_right a canonical]

theorem unionReads_idempotent (a : ReadEffect) (canonical : a.Canonical) : unionReads a a = a := by
  apply effect_ext (unionReads_canonical ..) canonical
  · intro slot positive bounded
    simp only [unionReads_bit _ _ slot positive bounded, Bool.or_self]
  · intro slot positive bounded
    simp only [unionReads_callee_bit _ _ slot positive bounded, Bool.or_self]
  · exact Bool.or_self _
  · exact Bool.or_self _

def collectReads (effects : List ReadEffect) : ReadEffect := effects.foldr unionReads noReads

theorem collectReads_canonical (effects : List ReadEffect) : (collectReads effects).Canonical := by
  cases effects
  · exact noReads_canonical
  · exact unionReads_canonical ..

theorem collectReads_append (a b : List ReadEffect) :
    collectReads (a ++ b) = unionReads (collectReads a) (collectReads b) := by
  induction a with
  | nil => exact (unionReads_empty_left _ (collectReads_canonical b)).symm
  | cons head tail ih =>
      simp only [List.cons_append, collectReads, List.foldr_cons] at ih ⊢
      rw [ih, unionReads_assoc]

theorem foldl_collectReads (initial : ReadEffect) (canonical : initial.Canonical) (effects : List ReadEffect) :
    effects.foldl unionReads initial = unionReads initial (collectReads effects) := by
  induction effects generalizing initial with
  | nil => exact (unionReads_empty_right initial canonical).symm
  | cons head tail ih =>
      simp only [List.foldl_cons, collectReads, List.foldr_cons]
      rw [ih _ (unionReads_canonical ..), unionReads_assoc]
      rfl

theorem collectReads_foldl (effects : List ReadEffect) :
    effects.foldl unionReads noReads = collectReads effects := by
  rw [foldl_collectReads noReads noReads_canonical, unionReads_empty_left _ (collectReads_canonical effects)]

end Silver.ScalarReadEffects
