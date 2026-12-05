module

public import Silver.PredicateConditionAdmission

@[expose] public section

namespace Silver.Predicate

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
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [readPrimary] <;> rfl

end Silver.Predicate
