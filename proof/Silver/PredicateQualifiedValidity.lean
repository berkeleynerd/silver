module

public import Silver.PredicateConditionAdmission

@[expose] public section

namespace Silver.Predicate

private theorem validity_primary_at {text : Source} {context : ParseContext} {p : Nat}
    (facts : ActiveFlow) (initials : ArrayBindings.Initials) (mask : PackageBindings.NameSpan)
    (positive : p ≠ 0) (ungrouped : Compose.fixedAfter text p "(" false = 0)
    (emptyArrays : context.arrayNames = []) (atom : booleanAtomAfter text context p = 0)
    (allowed : context.argumentEffectsAllowed = true) (after : Nat)
    (lookup : context.callAfter text p .validity mask = after) :
    readPrimary text context p facts initials mask =
      if after = 0 then invalidCondition facts
      else ⟨after, {facts with path := facts.path.assumeValid}, {facts with path := facts.path.assumeInvalid}⟩ := by
  have noArray : booleanArrayAfter text context p facts = 0 := by
    simp [booleanArrayAfter, emptyArrays, ArrayBindings.lookup, ArrayBindings.lookupFrom]
  rw [readPrimary]
  simp only [positive, ungrouped, noArray, atom, maskedOperand_zero, allowed, lookup,
    ne_eq, not_true_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- The two accepted calls refine the original flow in opposite directions.
Hiding the runtime package or masking only its first identifier returns both
invalid flows. The source positions are Ada's one-based half-open spans. -/
theorem qualified_validity_results (facts : ActiveFlow) (initials : ArrayBindings.Initials) :
    let queryText := "with Silver_Arguments; Silver_Arguments.Input_Is_Valid".toList.map Char.toNat
    let procedureContext : ParseContext := {names := [], hasArguments := false, procedureEffects := true}
    let boundContext : ParseContext := {names := [], hasArguments := true}
    let accepted : ConditionResult :=
      ⟨55, {facts with path := facts.path.assumeValid}, {facts with path := facts.path.assumeInvalid}⟩
    readPrimary queryText procedureContext 24 facts initials = accepted ∧
    readPrimary queryText boundContext 24 facts initials = accepted ∧
    readPrimary queryText {boundContext with argumentsHidden := true} 24 facts initials = invalidCondition facts ∧
    readPrimary queryText procedureContext 24 facts initials ⟨6, 22⟩ = invalidCondition facts ∧
    readPrimary queryText {procedureContext with maskFirst := 6, maskAfter := 22}
      24 facts initials = invalidCondition facts := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact validity_primary_at facts initials _ (by decide) (by decide +kernel) rfl
        (by decide +kernel) rfl 55 (by decide +kernel)
    | exact validity_primary_at facts initials _ (by decide) (by decide +kernel) rfl
        (by decide +kernel) rfl 0 (by decide +kernel)

end Silver.Predicate
