module

public import Silver.ScalarControlPackageHidden

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate ApplicationPackageEffects

/-- Only a physical scalar-name atom can erase to a bare name. Parentheses,
operators and subscripts preserve their own constructors during erasure. -/
theorem erased_name {term : IntegerOperand} {slot : Nat}
    (erased : term.callFree = some (.name slot)) : term = .existing (.name slot) := by
  cases term with
  | existing e => exact congrArg IntegerOperand.existing (Option.some.inj erased)
  | call => contradiction
  | indexed array index =>
    obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp erased
    contradiction
  | unary op inner =>
    obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp erased
    cases op <;> contradiction
  | binary op left right =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp erased
    obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp rest
    cases op <;> contradiction

private theorem name_before_tail {text : Source} {tokens : OperatorGrammar text BinaryOperator}
    {operand : Grammar text IntegerOperand} {first last slot}
    (walk : TailAt tokens operand IntegerOperand.binary first last)
    (bare : last.value.term = .existing (.name slot)) : first.value.term = .existing (.name slot) := by
  induction walk with
  | stop => exact bare
  | next _ _ _ ih => exact False.elim (by cases ih bare)

private theorem name_at_head {text : Source} {g : Grammar text IntegerOperand} {p v slot allow}
    (parsed : (integers g allow).At p v) (bare : v.value.term = .existing (.name slot)) :
    ∃ q a, g.At q a ∧ a.value.term = .existing (.name slot) := by
  obtain ⟨signed, first, tail⟩ := parsed
  have atSign := name_before_tail tail bare
  cases first with
  | minimum => cases atSign
  | signed => contradiction
  | ordinary _ _ _ term =>
    obtain ⟨factor, parsedFactor, remaining⟩ := term
    have start := name_before_tail remaining atSign
    cases parsedFactor with
    | primary _ atom => exact ⟨_, _, atom, start⟩
    | absolute => contradiction

private theorem primary_leaf {file : OriginalFile} {ctx catalog mask selectCall args kind leaf p v}
    (read : PrimaryAt file ctx catalog mask selectCall args kind leaf p v)
    (absent : ∀ call, v ≠ callResult file p kind call) : leaf.At p v := by
  cases read with
  | leaf _ parsed => exact parsed
  | call _ _ => exact False.elim (absent _ rfl)

/-- The integer grammar's original source spelling resolves to the same row
when that row is referred to by its own spelling. This includes arbitrary
shadowed tables, qualified names and inputs deep in a call. -/
theorem bare_original {file : OriginalFile} {ctx catalog mask previous mode p v slot}
    (row : OriginalRow ctx (.integer slot))
    (parsed : (integerLevel file ctx catalog mask ctx.scalarNames previous mode).At p v)
    (bare : v.value.term.callFree = some (.name slot)) : OriginalLookup file.prefixBytes ctx (.integer slot) := by
  obtain ⟨_, _, atom, same⟩ := name_at_head parsed (erased_name bare)
  cases atom with
  | grouped => contradiction
  | atom _ selected =>
    have indexed := primary_leaf (kind := .integer) selected (by
      intro call equal
      rw [equal] at same
      contradiction)
    cases indexed with
    | indexed => contradiction
    | leaf plain =>
      cases plain.2 with
      | shape => cases same
      | ordinary object =>
        cases object with
        | unsigned | signed => cases same
        | @name ref index _ _ _ _ refSource found present _ =>
          change IntegerOperand.existing (.name index) = .existing (.name slot) at same
          cases same
          cases refSource with
          | bare => exact scalar_lookup_original row found
          | qualified positive _ _ _ _ =>
            have qualifying :=  scalarLookupFrom_qualifier found present
            simp only [QualifiedNames.qualifierMatches, Nat.ne_of_gt positive, ite_false,
              row.2.2.1, Nat.lt_irrefl, decide_false, Bool.false_and, Bool.false_eq_true] at qualifying

private theorem candidate_name {analysis : Integer.Analysis} {target threshold bounds slot value}
    (selected : Integer.guardCandidate analysis target threshold bounds = some (slot, value)) :
    target = .name slot := by
  cases target <;> simp only [Integer.guardCandidate] at selected <;> try contradiction
  split at selected
  · cases selected
    rfl
  · contradiction

private theorem comparison_preserves {analysis : Integer.Analysis} {left right : Integer.Expr} {slot}
    (noLeft : left ≠ .name slot) (noRight : right ≠ .name slot) (flow : Flow) (op truth) :
    Integer.refineComparison analysis flow.scalars op left right truth slot = flow.scalars slot := by
  cases l : left.infer flow.scalars with
  | none => simp only [Integer.refineComparison, l]
  | some low =>
    cases r : right.infer flow.scalars with
    | none => simp only [Integer.refineComparison, l, r]
    | some high =>
      simp only [Integer.refineComparison, l, r]
      cases first : Integer.guardCandidate analysis left right high with
      | some pair =>
        obtain ⟨index, value⟩ := pair
        exact Integer.Ranges.refineName_other (fun same => noLeft (same.symm ▸ candidate_name first))
      | none =>
        cases second : Integer.guardCandidate analysis right left low with
        | none => rfl
        | some pair =>
          obtain ⟨index, value⟩ := pair
          exact Integer.Ranges.refineName_other (fun same => noRight (same.symm ▸ candidate_name second))

/-- A comparison can change the range of neither hidden operand. Original
name resolution discharges the two erasure exclusions at the physical site. -/
theorem comparison_fixed {left right : IntegerOperand} {slot}
    (a : left.callFree ≠ some (.name slot)) (b : right.callFree ≠ some (.name slot))
    (caller : Caller) (flow op truth) :
    (comparisonFlows caller flow op left right truth).scalars slot = flow.scalars slot := by
  cases l : left.callFree with
  | none => simp only [comparisonFlows, l]
  | some x =>
    cases r : right.callFree with
    | none => simp only [comparisonFlows, l, r]
    | some y =>
      simp only [comparisonFlows, l, r]
      exact comparison_preserves (fun same => a (l.trans (congrArg some same)))
        (fun same => b (r.trans (congrArg some same))) flow op truth

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
