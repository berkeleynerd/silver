module

public import Silver.ApplicationPackageCallSyntaxUnique

@[expose] public section

namespace Silver.ApplicationPackageBodies.SourceSyntax
open ApplicationPackages Compose Predicate Recursive

/-- Every lowering of the same original recursive invocation has the same
statements. The mutually recursive arm comparison also identifies the final
native arm state, fixing the input for an optional ELSE and closing tokens. -/
theorem TailCodeAt.unique {readers names source stop required seen result otherResult left right}
    (one : TailCodeAt readers names source stop required seen result left)
    (two : TailCodeAt readers names source stop required seen otherResult right) : left = right := by
  apply TailCodeAt.rec
    (motive_1 := fun source _ code _ => ∀ {result' other},
      StatementCodeAt readers names source result' other → code = other)
    (motive_2 := fun source before after arms _ => ∀ {after' other},
      ArmsCodeAt readers names source before after' other → after = after' ∧ arms = other)
    (motive_3 := fun source state code _ => ∀ {other},
      ElseCodeAt readers names source state other → code = other)
    (motive_4 := fun source stop required seen _ code _ => ∀ {result' other},
      TailCodeAt readers names source stop required seen result' other → code = other)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ one two
  · intro source result item _ noIf noFor _ _ reading _ _ other
    cases other with
    | basic _ _ _ _ _ otherReading => rw [reading.unique otherReading]
    | conditional _ keyword _ _ _ => exact False.elim (keyword noIf)
    | counted _ _ keyword _ _ _ _ | array _ _ keyword _ _ _ => exact False.elim (keyword noFor)
  · intro source state result arms otherwise _ keyword _ _ _ armsIH elseIH _ _ other
    cases other with
    | basic _ missing _ _ _ _
    | counted _ missing _ _ _ _ _
    | array _ missing _ _ _ _ => exact False.elim (keyword missing)
    | conditional _ _ branches alternative _ =>
      obtain ⟨sameState, sameArms⟩ := armsIH branches
      cases sameState
      rw [sameArms, elseIH alternative]
  · intro source iteration result lower upper body _ noIf keyword header kind bounds _ insideIH _ _ other
    cases other with
    | basic _ _ missing _ _ _ => exact False.elim (keyword missing)
    | conditional _ present _ _ _ => exact False.elim (present noIf)
    | array _ _ _ _ different _ => simp [kind] at different
    | counted _ _ _ parsed _ otherBounds inside =>
      cases Option.some.inj (header.header.symm.trans parsed.header)
      obtain ⟨low, high⟩ := bounds.unique otherBounds
      rw [low, high, insideIH inside]
  · intro source iteration result body _ noIf keyword header kind _ insideIH _ _ other
    cases other with
    | basic _ _ missing _ _ _ => exact False.elim (keyword missing)
    | conditional _ present _ _ _ => exact False.elim (present noIf)
    | counted _ _ _ _ different _ _ => simp [kind] at different
    | array _ _ _ parsed _ inside =>
      cases Option.some.inj (header.header.symm.trans parsed.header)
      rw [insideIH inside]
  · intro source before read after condition body parsed guard _ finished insideIH _ _ other
    cases other with
    | last parsed' guard' inside' finished' =>
      cases Option.some.inj (parsed.symm.trans parsed')
      exact ⟨Statement.ArmStep.finished.inj (finished.symm.trans finished'),
        by rw [condition_unique guard guard', insideIH inside']⟩
    | next parsed' _ _ continued' _ =>
      cases Option.some.inj (parsed.symm.trans parsed')
      cases finished.symm.trans continued'
  · intro source before read after final condition body rest parsed guard _ continued _ insideIH restIH _ _ other
    cases other with
    | last parsed' _ _ finished' =>
      cases Option.some.inj (parsed.symm.trans parsed')
      cases continued.symm.trans finished'
    | next parsed' guard' inside' continued' rest' =>
      cases Option.some.inj (parsed.symm.trans parsed')
      cases Statement.ArmStep.continued.inj (continued.symm.trans continued')
      obtain ⟨sameFinal, sameRest⟩ := restIH rest'
      exact ⟨sameFinal, by rw [condition_unique guard guard', insideIH inside', sameRest]⟩
  · intro source state missing _ other
    cases other with
    | absent => rfl
    | present present _ => exact False.elim (present missing)
  · intro source state body present _ insideIH _ other
    cases other with
    | absent missing => exact False.elim (present missing)
    | present _ inside' => exact insideIH inside'
  · intro source stop required seen _ stopped _ _ _ other
    cases other with
    | done => rfl
    | next _ proceed _ _ _ _ => simp [stopped] at proceed
  · intro source stop required seen first result head rest _ proceed returned _ _ _ headIH restIH _ _ other
    cases other with
    | done _ stopped _ => simp [proceed] at stopped
    | next _ _ returned' item' _ rest' =>
      cases returned.symm.trans returned'
      rw [headIH item', restIH rest']

end Silver.ApplicationPackageBodies.SourceSyntax
