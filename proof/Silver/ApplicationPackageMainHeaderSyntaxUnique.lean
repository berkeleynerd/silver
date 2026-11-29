module

public import Silver.ApplicationPackageOriginalScalarHeaders
public import Silver.ScalarArrayGrammarSyntax

@[expose] public section

namespace Silver.ApplicationPackageScalarHeaders
open Compose Compose.Expressions Predicate ApplicationPackageInitializers

private theorem endpoint_unique {text : Source} {names arrays position after₁ after₂ left right}
    (bounded : position ≤ text.length + 1)
    (one : ScalarExpression.ArrayGrammar.SourceAt text names arrays 0 0 .allElements true
      position ⟨after₁, left⟩)
    (two : ScalarExpression.ArrayGrammar.SourceAt text names arrays 0 0 .allElements true
      position ⟨after₂, right⟩) : left = right :=
  congrArg ScalarExpression.Parsed.expression
    (Option.some.inj ((one.canonical bounded).symm.trans (two.canonical bounded)))

private theorem range_unique {text names arrays position base result₁ result₂ left right}
    (one : RangeSyntaxAt text names arrays position base result₁ left)
    (two : RangeSyntaxAt text names arrays position base result₂ right) : left = right := by
  cases one with
  | absent missing =>
    cases two with
    | absent => rfl
    | present start => exact False.elim (start missing)
  | @present low high lower _ start readLow lowSource _ _ highSource =>
    cases two with
    | absent missing => exact False.elim (start missing)
    | @present otherLow otherHigh otherLower _ _ otherReadLow otherLowSource _ _ otherHighSource =>
      have sameLower : lower = otherLower := readLow.symm.trans otherReadLow
      rw [← sameLower] at otherHighSource
      have lows : low = otherLow := endpoint_unique
        (fixedAfter_result_bound text position "range" true (by decide)) lowSource otherLowSource
      have highs : high = otherHigh := endpoint_unique
        (fixedAfter_result_bound text lower.after ".." false (by decide)) highSource otherHighSource
      rw [lows, highs]

private theorem header_unique {text state} {left right : Header}
    (one : left.SourceAt text state) (two : right.SourceAt text state) : left = right := by
  cases left with
  | mk firstState firstExpressions =>
    cases right with
    | mk secondState secondExpressions =>
      have states : firstState = secondState := one.1.trans two.1.symm
      have expressions : firstExpressions = secondExpressions := range_unique one.2 two.2
      rw [states, expressions]

/- A single declaration step determines its successor and whether it contributes
   a header. Skipped alternatives can share the same native reader. -/
private inductive HeaderWalk (text : Source) (following : ParserState → ParserState)
    (isScalar : ParserState → Prop) : ParserState → List Header → Prop
  | done {state : ParserState} : fixedAfter text state.position "begin" true ≠ 0 →
      HeaderWalk text following isScalar state []
  | skip {state next : ParserState} {headers : List Header} : fixedAfter text state.position "begin" true = 0 →
      ¬ isScalar state → following state = next →
      HeaderWalk text following isScalar next headers → HeaderWalk text following isScalar state headers
  | scalar {state next : ParserState} {head : Header} {rest : List Header} :
      fixedAfter text state.position "begin" true = 0 →
      isScalar state → following state = next → head.SourceAt text state →
      HeaderWalk text following isScalar next rest → HeaderWalk text following isScalar state (head :: rest)

private theorem walk_unique {text following isScalar state left right}
    (one : HeaderWalk text following isScalar state left)
    (two : HeaderWalk text following isScalar state right) : left = right := by
  induction one generalizing right with
  | done stop =>
    cases two with
    | done => rfl
    | skip more | scalar more => exact False.elim (stop more)
  | skip more skipped step _ ih =>
    cases two with
    | done stop => exact False.elim (stop more)
    | scalar _ selected => exact False.elim (skipped selected)
    | skip _ _ otherStep rest =>
      obtain rfl := step.symm.trans otherStep
      exact ih rest
  | scalar more selected step head _ ih =>
    cases two with
    | done stop => exact False.elim (stop more)
    | skip _ skipped => exact False.elim (skipped selected)
    | scalar _ _ otherStep otherHead rest =>
      obtain rfl := step.symm.trans otherStep
      rw [header_unique head otherHead, ih rest]

private def topScalar (text : Source) (arguments : Bool) (state : ParserState) : Prop :=
  (callableDeclarationAt text state arguments).position = 0 ∧
    (arrayTypeDeclarationAt text state arguments).position = 0 ∧
    (subtypeDeclarationAt text state arguments).position = 0 ∧
    (scalarDeclarationAt text state arguments).position ≠ 0

private theorem top_walk {text arguments entry declarations final headers}
    (source : TopHeadersAt text arguments entry declarations final headers) :
    HeaderWalk text (fun state => declarationAt text state arguments) (topScalar text arguments) entry headers := by
  induction source with
  | done _ stop => exact .done stop
  | callable _ more accepted _ ih =>
    refine .skip more (fun chosen => accepted chosen.1) ?_ ih
    simp [declarationAt_callable_equation, accepted]
  | arrayType _ more noCallable first _ ih =>
    have read := array_type_declaration_complete first
    have positive := array_type_declaration_positive first
    refine .skip more ?_ ?_ ih
    · simp [topScalar, read, positive]
    · simp [declarationAt_callable_equation, noCallable, read, positive]
  | string _ more noCallable noSubtype noScalar noArray noBoolean first noArrayType _ ih =>
    refine .skip more (fun chosen => chosen.2.2.2 noScalar) ?_ ih
    simpa [declarationAt_callable_equation, noCallable, noArrayType, noSubtype, noScalar,
      noArray, noBoolean, objectDeclarationAt] using (declaration_complete first)
  | scalar _ more noCallable noSubtype first noArrayType header _ ih =>
    have read := scalar_declaration_complete first
    have positive := scalar_declaration_positive first
    refine .scalar more ⟨noCallable, noArrayType, noSubtype, read.symm ▸ positive⟩ ?_ header ih
    simp [declarationAt_callable_equation, noCallable, noArrayType, noSubtype, read, positive]
  | array _ more noCallable noSubtype noScalar first noArrayType _ ih =>
    refine .skip more (fun chosen => chosen.2.2.2 noScalar) ?_ ih
    simp [declarationAt_callable_equation, noCallable, noArrayType, noSubtype, noScalar,
      array_declaration_complete first, array_declaration_positive first]
  | booleanArray _ more noCallable noSubtype noScalar first noArrayType _ ih =>
    refine .skip more (fun chosen => chosen.2.2.2 noScalar) ?_ ih
    simp [declarationAt_callable_equation, noCallable, noArrayType, noSubtype, noScalar,
      boolean_array_declaration_complete first, boolean_array_declaration_positive first]
  | subtype _ more noCallable first noArrayType _ ih =>
    have read := subtype_declaration_complete first
    have positive := subtype_declaration_positive first
    refine .skip more ?_ ?_ ih
    · simp [topScalar, read, positive]
    · simp [declarationAt_callable_equation, noCallable, noArrayType, read, positive]
  | boolean _ more noCallable noSubtype noScalar noArray first noArrayType _ ih =>
    refine .skip more (fun chosen => chosen.2.2.2 noScalar) ?_ ih
    simp [declarationAt_callable_equation, noCallable, noArrayType, noSubtype, noScalar,
      noArray, boolean_declaration_complete first, boolean_declaration_positive first]

private def localNext (text : Source) (arguments : Bool) (state : ParserState) : ParserState :=
  let scalar := scalarDeclarationAt text state arguments
  if scalar.position ≠ 0 then scalar else booleanDeclarationAt text state arguments

private theorem local_walk {text arguments state integers booleans checks booleanChecks final headers}
    (source : LocalHeadersAt text arguments state integers booleans checks booleanChecks final headers) :
    HeaderWalk text (localNext text arguments)
      (fun state => (scalarDeclarationAt text state arguments).position ≠ 0) state headers := by
  induction source with
  | done _ stop => exact .done stop
  | integer _ more first _ _ header _ ih =>
    have read := scalar_declaration_complete first
    have positive := scalar_declaration_positive first
    refine .scalar more (read.symm ▸ positive) ?_ header ih
    simp [localNext, read, positive]
  | boolean _ more noScalar first _ _ _ ih =>
    refine .skip more (fun accepted => accepted noScalar) ?_ ih
    simp [localNext, noScalar, boolean_declaration_complete first]

private theorem local_unique {text arguments state integers₁ booleans₁ checks₁ booleanChecks₁ final₁ left
    integers₂ booleans₂ checks₂ booleanChecks₂ final₂ right}
    (one : LocalHeadersAt text arguments state integers₁ booleans₁ checks₁ booleanChecks₁ final₁ left)
    (two : LocalHeadersAt text arguments state integers₂ booleans₂ checks₂ booleanChecks₂ final₂ right) :
    left = right :=
  walk_unique (local_walk one) (local_walk two)

private theorem callable_unique {text arguments state functions₁ procedures₁ final₁ left
    functions₂ procedures₂ final₂ right}
    (one : CallableHeadersAt text arguments state functions₁ procedures₁ final₁ left)
    (two : CallableHeadersAt text arguments state functions₂ procedures₂ final₂ right) : left = right := by
  induction one generalizing functions₂ procedures₂ final₂ right with
  | done _ stop =>
    cases two with
    | done => rfl
    | function _ more | procedure _ more | other _ more => exact False.elim (stop more)
  | function _ more first _ ih =>
    cases two with
    | done _ stop => exact False.elim (stop more)
    | procedure _ _ noFunction | other _ _ noFunction => exact False.elim (first.original.accepted noFunction)
    | function _ _ second rest => rw [local_unique first.locals second.locals, ih rest]
  | procedure _ more noFunction first _ ih =>
    cases two with
    | done _ stop => exact False.elim (stop more)
    | function _ _ other => exact False.elim (other.original.accepted noFunction)
    | other _ _ _ noProcedure => exact False.elim (first.original.accepted noProcedure)
    | procedure _ _ _ second rest => rw [local_unique first.locals second.locals, ih rest]
  | other _ more noFunction noProcedure _ _ ih =>
    cases two with
    | done _ stop => exact False.elim (stop more)
    | function _ _ first => exact False.elim (first.original.accepted noFunction)
    | procedure _ _ _ first => exact False.elim (first.original.accepted noProcedure)
    | other _ _ _ _ _ rest => exact ih rest

/-- Main and all its declared callables have a unique raw scalar-header inventory
    for their original source history. -/
theorem MainHeaders.SourceAt.unique {text arguments entry final inventory} {left right : MainHeaders}
    {declarations : MainInventory.SourceAt text arguments entry final inventory}
    (one : left.SourceAt declarations) (two : right.SourceAt declarations) : left = right := by
  cases left with
  | mk leftTop leftCallables =>
    cases right with
    | mk rightTop rightCallables =>
      have top : leftTop = rightTop := walk_unique (top_walk one.1) (top_walk two.1)
      have callables : leftCallables = rightCallables := callable_unique one.2 two.2
      rw [top, callables]

end Silver.ApplicationPackageScalarHeaders
