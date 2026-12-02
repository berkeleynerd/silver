module

public import Silver.ScalarCallStringPrefixes
public import Silver.ScalarInitializerStringScan

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Integer NativeText StringReader StringPrefixes

/-- The flat scan needs these fields at the next original leaf. -/
def prefixEstimate (s : Fields) : TextEstimate := ⟨s.length, s.first, s.last⟩

def geometryRejected (s : Fields) (v : ValueResult) : Prop :=
  s.length.dynamicCount = 0 ∧ v.dynamicSeen = false ∧
    ((concatenatedFirst s.state v).isEmpty = true ∨ (concatenatedLast s.state v).isEmpty = true)

instance (s : Fields) (v : ValueResult) : Decidable (geometryRejected s v) := inferInstanceAs (Decidable (_ ∧ _))

/-- Dynamic leaves disable index tracking. A static leaf carries both
physical endpoints, including the right endpoint of a null slice. -/
structure LeafEstimate (value : ValueResult) (estimated : TextEstimate) : Prop where
  length : estimated.length = value.lengthSummary
  ends : value.dynamicSeen = false → estimated.first = value.firstIndex ∧ estimated.last = value.lastIndex

theorem extend_native (s : Fields) (v : ValueResult) (r : TextEstimate)
    (charge : s.operands = 0 → s.length.staticLength = 0) (leaf : LeafEstimate v r) :
    StringPrefixes.extend (prefixEstimate s) r =
      if geometryRejected s v then none else some (prefixEstimate (s.append true v)) := by
  rcases r with ⟨size, first, last⟩
  obtain ⟨sizeEq, endpoints⟩ := leaf
  change size = v.lengthSummary at sizeEq
  subst size
  cases dynamic : v.dynamicSeen with
  | true =>
    simp [StringPrefixes.extend, geometryRejected, prefixEstimate, Fields.append, StringReader.fields, Fields.state,
      Action.update, ValueResult.lengthSummary, LengthSummary.add, dynamic]
  | false =>
    obtain ⟨firstEq, lastEq⟩ := endpoints dynamic
    change first = v.firstIndex at firstEq
    change last = v.lastIndex at lastEq
    subst first; subst last
    by_cases static : s.length.dynamicCount = 0
    · have initial : (s.operands = 0 ∨ s.length.staticLength = 0 ∧ s.length.dynamicCount = 0) ↔ s.length.staticLength = 0 :=
        ⟨fun h => h.elim charge And.left, fun h => Or.inr ⟨h, static⟩⟩
      let f := if s.length.staticLength = 0 then v.firstIndex else if s.length.minimumLength > 0 then s.first else s.first.join v.firstIndex
      have firstIs : concatenatedFirst s.state v = f := by
        change (if s.operands = 0 ∨ s.length.staticLength = 0 ∧ s.length.dynamicCount = 0 then _ else _) = _
        simp only [initial]
        rfl
      let total := s.length.add v.lengthSummary
      let lo : Int := f.lower + total.minimumLength - 1
      let hi : Int := f.upper + total.staticLength - 1
      let z := if s.length.staticLength = 0 then v.lastIndex else
        if f.isEmpty || !(decide (InRange lo ∧ InRange hi)) then Interval.empty else
          if total.minimumLength = 0 then (Interval.mk lo hi).join v.lastIndex else ⟨lo,hi⟩
      have limits : (lo < minValue ∨ lo > maxValue ∨ hi < minValue ∨ hi > maxValue) ↔ ¬(InRange lo ∧ InRange hi) := by
        unfold InRange
        omega
      have lastIs : concatenatedLast s.state v = z := by
        unfold concatenatedLast
        rw [firstIs]
        have minSize : (s.state.minimumLength : Int) + v.minimumLength = (total.minimumLength : Int) := by
          simp [total, Fields.state, LengthSummary.add, ValueResult.lengthSummary]
        have maxSize : (s.state.staticLength : Int) + v.staticLength +
            ((s.state.dynamicCount : Int) + (if v.dynamicSeen then 1 else 0)) * maxSourceLength = (total.staticLength : Int) := by
          simp [total, Fields.state, LengthSummary.add, ValueResult.lengthSummary, static, dynamic]
        rw [minSize, maxSize]
        change (if s.operands = 0 ∨ s.length.staticLength = 0 ∧ s.length.dynamicCount = 0 then _ else
          if f.isEmpty = true ∨ lo < minValue ∨ lo > maxValue ∨ hi < minValue ∨ hi > maxValue then _ else _) = _
        simp only [initial, limits]
        by_cases lowOk : InRange lo <;> simp [z, lowOk, lo, hi] at *
      have totalStatic : total.dynamicCount = 0 := by
        simp [total, LengthSummary.add, ValueResult.lengthSummary, static, dynamic]
      have written : StringPrefixes.extend (prefixEstimate s) ⟨v.lengthSummary,v.firstIndex,v.lastIndex⟩ =
          if f.isEmpty || z.isEmpty then none else some ⟨total,f,z⟩ := by
        change (if total.dynamicCount ≠ 0 then _ else _) = _
        rw [ite_eq_right (not_not_intro totalStatic)]
        rfl
      have endState : prefixEstimate (s.append true v) = ⟨total,concatenatedFirst s.state v,concatenatedLast s.state v⟩ := by
        simp [prefixEstimate, Fields.append, StringReader.fields, Fields.state, Action.update, total, LengthSummary.add,
          ValueResult.lengthSummary, static, dynamic]
      rw [written, endState, firstIs, lastIs]
      simp [geometryRejected, static, dynamic, firstIs, lastIs]
    · simp [StringPrefixes.extend, geometryRejected, prefixEstimate, Fields.append, StringReader.fields, Fields.state,
        Action.update, ValueResult.lengthSummary, LengthSummary.add, static, dynamic]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
