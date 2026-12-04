module

public import Silver.ScalarControlGuardNames

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackageEffects

/-- Where a guard could narrow an Integer range, its target must come from
one of the guard's actual source operands. Eager Boolean operators discard
both subexpressions' branch refinements. -/
def ExcludesTarget (slot : Nat) : BooleanOperand → Prop
  | .existing condition => ScalarProcedures.Cell.integer slot ∉ conditionReads condition
  | .scalarCompare _ left right => left.callFree ≠ some (.name slot) ∧ right.callFree ≠ some (.name slot)
  | .grouped inner | .negated inner => ExcludesTarget slot inner
  | .shortCircuit _ left right => ExcludesTarget slot left ∧ ExcludesTarget slot right
  | .call _ | .textCompare _ | .indexed _ _ | .eager _ _ _ => True

private theorem text_fixed {relation : TextRelation} {caller checker flow outputs} (slot : Nat) (truth : Bool)
    (checked : relation.analyze caller checker flow = some outputs) : (outputs truth).scalars slot = flow.scalars slot := by
  obtain ⟨a, _, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨b, _, done⟩ := Option.bind_eq_some_iff.mp rest
  split at done
  · cases done
    unfold TextOperator.outcome
    split
    · split <;> rfl
    · rfl
  · contradiction

theorem ExcludesTarget.preserved {slot : Nat} {caller checker flow} {term : BooleanOperand} {outputs bounds}
    (source : ExcludesTarget slot term) (checked : term.analyze caller checker flow = some outputs)
    (incoming : flow.scalars slot = some bounds) (nonempty : bounds.isEmpty = false) :
    ∀ truth, (outputs truth).scalars slot = some bounds := by
  induction term generalizing flow outputs with
  | existing cond =>
    unfold BooleanOperand.analyze at checked
    split at checked
    · cases checked
      exact fun _ => condition_refine_unread source incoming nonempty
    · contradiction
  | call key =>
    unfold BooleanOperand.analyze at checked
    split at checked <;> cases checked
    exact fun _ => incoming
  | scalarCompare op left right =>
    unfold BooleanOperand.analyze at checked
    split at checked <;> cases checked
    exact fun truth => (comparison_fixed source.1 source.2 caller flow op truth).trans incoming
  | textCompare rel => exact fun truth => (text_fixed slot truth checked).trans incoming
  | indexed array index =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp checked
    split at rest <;> cases rest
    exact fun _ => incoming
  | grouped inner ih => exact ih source checked incoming
  | negated inner ih =>
    obtain ⟨flows, accepted, rfl⟩ := Option.map_eq_some_iff.mp checked
    exact fun truth => ih source accepted incoming (!truth)
  | shortCircuit reached left right first second =>
    obtain ⟨l, accepted, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨r, checkedRight, rfl⟩ := Option.map_eq_some_iff.mp rest
    have lhs := first source.1 accepted incoming
    have rhs := second source.2 checkedRight (lhs reached)
    intro truth
    unfold shortCircuitFlows
    split
    · exact rhs truth
    · exact Integer.Ranges.join_fixed (lhs truth) (rhs truth) nonempty
  | eager op left right =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp rest
    exact fun _ => incoming

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
