module

public import Silver.ProcedureNameReadings
public import Silver.ProcedureNameQualified
public import Silver.ScalarExpressionAdmission
public import Silver.ScalarProcedureSyntax

@[expose] public section

namespace Silver.Predicate
open Compose ScalarProcedures

private theorem skipAt_eq_scalarSkip (text : Source) (position : Nat) :
    skipAt text position = ScalarExpression.skip text position := rfl

theorem ActualNameFreeTrace.scalarSymbol {text : Source}
    {position byte finish limit targetFirst targetAfter : Nat}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.SymbolAt text position byte finish)
    (ordinary : OrdinarySymbol byte) (positionBound : position ≤ text.length + 1)
    (finishBound : finish ≤ limit) :
    ActualNameFreeTrace text limit targetFirst targetAfter finish := by
  have skipped := ScalarExpression.skip_bounds text position positionBound
  rcases source with ⟨positive, within, found, rfl⟩
  apply trace.symbol (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) rfl (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega)
  simpa only [show skipAt text position = ScalarExpression.skip text position from rfl, found] using ordinary

theorem ActualNameFreeTrace.scalarSign {text : Source}
    {position limit targetFirst targetAfter : Nat}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (fixed : skipAt text position = position)
    (sign : ScalarExpression.Sign (Cursor.byteAt text position))
    (before : position < limit) :
    ActualNameFreeTrace text limit targetFirst targetAfter (position + 1) := by
  apply trace.symbol before fixed before
  rcases sign with plus | minus
  · rw [plus]; unfold OrdinarySymbol; decide
  · rw [minus]; unfold OrdinarySymbol; decide

theorem ActualNameFreeTrace.scalarOpening {text : Source}
    {position limit targetFirst targetAfter : Nat}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.Opens text position)
    (positionBound : position ≤ text.length + 1)
    (innerBefore : ScalarExpression.inner text position < limit) :
    ActualNameFreeTrace text limit targetFirst targetAfter (ScalarExpression.inner text position) := by
  have bounds := ScalarExpression.opens_bounds positionBound source
  have within := source.2.1
  have first := ScalarExpression.skip_bounds text position positionBound
  have next := ScalarExpression.skip_bounds text (ScalarExpression.skip text position + 1) (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega)
  have opening : ScalarExpression.SymbolAt text position 40 (ScalarExpression.skip text position + 1) :=
    ⟨source.1, source.2.1, source.2.2.1, rfl⟩
  have advanced := trace.scalarSymbol opening (by unfold OrdinarySymbol; decide) positionBound (by
    change ScalarExpression.skip text (ScalarExpression.skip text position + 1) < limit at innerBefore
    omega)
  apply advanced.skipped
  · change ScalarExpression.inner text position ≠ 0
    omega
  · exact innerBefore
  · omega

private theorem atom_not_dot {text names maskFirst maskAfter allowSign position value}
    (source : ScalarExpression.AtomAt text names maskFirst maskAfter allowSign position value) :
    Cursor.byteAt text (ScalarExpression.skip text position) ≠ 46 := by
  cases source with
  | unsigned _ _ _ literal => exact scalarLiteral_not_dot literal
  | signed _ _ sign _ _ => rcases sign with plus | minus <;> omega
  | name _ _ _ _ reference _ _ _ =>
      cases reference with
      | bare _ identifier _ | qualified _ identifier _ _ _ =>
          simpa only [show QualifiedNames.skip = ScalarExpression.skip from rfl,
            show ∀ t p, ScalarExpression.skip t (ScalarExpression.skip t p) = ScalarExpression.skip t p
              from QualifiedNames.skip_idempotent] using identifier_not_dot identifier

theorem scalarAtom_skip_not_dot {text names maskFirst maskAfter allowSign position value}
    (source : ScalarExpression.AtomAt text names maskFirst maskAfter allowSign
      (ScalarExpression.skip text position) value) :
    Cursor.byteAt text (skipAt text position) ≠ 46 := by
  have found := atom_not_dot source
  change Cursor.byteAt text (QualifiedNames.skip text (QualifiedNames.skip text position)) ≠ 46 at found
  rwa [QualifiedNames.skip_idempotent] at found

theorem ActualNameFreeTrace.scalarOperator {text : Source}
    {position finish limit targetFirst targetAfter : Nat}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.BinaryTokenAt text (ScalarExpression.skip text position) finish)
    (positionBound : position ≤ text.length + 1) (finishBound : finish ≤ limit)
    (boundary : NameBoundary text finish limit) :
    ActualNameFreeTrace text limit targetFirst targetAfter finish := by
  have first := ScalarExpression.skip_bounds text position positionBound
  have bounds := ScalarExpression.binaryToken_bounds source
  cases source with
  | symbol positive within operator =>
      apply trace.symbol (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) rfl (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega)
      rcases operator with plus | minus | times
      · rw [show skipAt text position = ScalarExpression.skip text position from rfl, plus]; unfold OrdinarySymbol; decide
      · rw [show skipAt text position = ScalarExpression.skip text position from rfl, minus]; unfold OrdinarySymbol; decide
      · rw [show skipAt text position = ScalarExpression.skip text position from rfl, times]; unfold OrdinarySymbol; decide
  | divide positive within operator _ =>
      apply trace.symbol (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) rfl (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega)
      rw [show skipAt text position = ScalarExpression.skip text position from rfl, operator]
      unfold OrdinarySymbol
      decide
  | word positive identifier _ =>
      exact (trace.identifier (first := ScalarExpression.skip text position) (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) rfl (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) identifier finishBound boundary).2

theorem ActualNameFreeTrace.scalarAtom {text : Source} {names : ScalarExpression.Environment}
    {maskFirst maskAfter position target limit targetFirst targetAfter : Nat}
    {allowSign : Bool} {value : ScalarExpression.Parsed}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.AtomAt text names maskFirst maskAfter allowSign position value)
    (positionBound : position ≤ text.length + 1) (finishBound : value.after ≤ limit)
    (targetFound : ScalarExpression.lookup text names targetFirst targetAfter = target) :
    integerMentions target value.expression = false ∧
      ActualNameFreeTrace text limit targetFirst targetAfter value.after := by
  have first := ScalarExpression.skip_bounds text position positionBound
  cases source with
  | unsigned _ _ _ number =>
      have bounds := ScalarLiteral.integer_bounds number
      exact ⟨rfl, trace.number (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) rfl number finishBound⟩
  | @signed value finish positive within sign _ number =>
      have bounds := ScalarLiteral.integer_bounds number
      have next := ScalarExpression.skip_bounds text (ScalarExpression.skip text position + 1) (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega)
      have atSign := trace.skipped positive (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) positionBound
      have afterSign := atSign.scalarSign (skipAt_idempotent _ _) sign (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega)
      exact ⟨rfl, afterSign.number (by (try dsimp only [ScalarExpression.inner] at *); (try simp only [skipAt_eq_scalarSkip] at *); omega) rfl number finishBound⟩
  | @name resolved index positive _ _ _ reference found indexPositive _ =>
      have atPosition : QualifiedNames.At text position resolved := by
        have equation := QualifiedNames.read_complete reference
        change QualifiedNames.read text (QualifiedNames.skip text position) = resolved at equation
        rw [QualifiedNames.read_skipped] at equation
        have success : (QualifiedNames.read text position).after ≠ 0 := by
          cases reference with
          | bare _ identifier _ =>
              have bounds := Named.identifier_bounds identifier
              rw [equation]
              dsimp only
              omega
          | qualified _ _ _ _ identifier =>
              have bounds := Named.identifier_bounds identifier
              rw [equation]
              dsimp only
              omega
        simpa only [equation] using QualifiedNames.read_sound text position success
      have following := trace.reference atPosition positionBound finishBound
      refine ⟨?_, following⟩
      cases atPosition with
      | bare namePositive identifier bare =>
          dsimp only at finishBound
          have start : position ≤ QualifiedNames.skip text position := first.1
          have bounds := Named.identifier_bounds identifier
          by_cases targetPositive : target = 0
          · simp only [integerMentions, targetPositive, beq_eq_false_iff_ne]
            exact Ne.symm indexPositive
          · obtain ⟨different, _⟩ := trace.scalarName (by omega) rfl
              (Nat.ne_of_gt namePositive) identifier finishBound (.inr bare) found targetFound targetPositive
            simpa only [integerMentions, beq_eq_false_iff_ne] using different.symm
      | qualified qualifierPositive _ _ _ _ =>
          by_cases targetPositive : target = 0
          · simp only [integerMentions, targetPositive, beq_eq_false_iff_ne]
            exact Ne.symm indexPositive
          · have different := scalarLookup_qualified_ne_bare
              (Nat.ne_of_gt qualifierPositive) found targetFound targetPositive
            simpa only [integerMentions, beq_eq_false_iff_ne] using different.symm

theorem integerMentions_binary {left right result : ScalarExpression.Parsed} {operator target : Nat}
    (source : ScalarExpression.binary left right operator = some result)
    (leftFree : integerMentions target left.expression = false)
    (rightFree : integerMentions target right.expression = false) :
    integerMentions target result.expression = false := by
  unfold ScalarExpression.binary at source
  repeat' first | split at source | (cases source <;> simp [integerMentions, leftFree, rightFree])

open ScalarExpression.Precedence

/-- A grammar fragment supplies the token boundary needed by a preceding word
and advances the name scanner over exactly the original source span. -/
structure ScalarTraceGrammar (text : Source) (limit targetFirst targetAfter target : Nat)
    (syntaxAt : Nat → ScalarExpression.Parsed → Prop) : Prop where
  bounds : SourceBounds text syntaxAt
  first : ∀ {p v}, syntaxAt p v → Cursor.byteAt text (ScalarExpression.skip text p) ≠ 46
  traverse : ∀ {p v}, syntaxAt p v → p ≤ text.length + 1 → v.after ≤ limit →
    ActualNameFreeTrace text limit targetFirst targetAfter p →
    integerMentions target v.expression = false ∧ ActualNameFreeTrace text limit targetFirst targetAfter v.after

theorem precedenceExpression_first {text : Source} {Primary : Nat → ScalarExpression.Parsed → Prop}
    (first : ∀ {p v}, Primary p v → Cursor.byteAt text (ScalarExpression.skip text p) ≠ 46)
    {sign p v} (reading : ScalarExpression.Precedence.ExpressionAt text Primary sign p v) :
    Cursor.byteAt text (ScalarExpression.skip text p) ≠ 46 := by
  have factor {p v} (source : ScalarExpression.Precedence.FactorAt text Primary p v) :
      Cursor.byteAt text (ScalarExpression.skip text p) ≠ 46 := by
    cases source with
    | primary _ item => exact first item
    | absolute word _ => obtain ⟨_, spelling⟩ := word.identifier; exact identifier_not_dot spelling
  cases reading with
  | expression head _ =>
    cases head with
    | ordinary _ _ _ item =>
      cases item with
      | term h _ =>
        simpa only [show ScalarExpression.skip = QualifiedNames.skip from rfl, QualifiedNames.skip_idempotent] using factor h
    | minimum _ _ minus _ _ => omega
    | signed _ _ permission _ _ => change ScalarExpression.Sign _ at permission; rcases permission with plus | minus <;> omega

namespace ScalarTraceGrammar

variable {text : Source} {limit targetFirst targetAfter target : Nat}
variable {Atom Group Primary Operand : Nat → ScalarExpression.Parsed → Prop}

private theorem symbol_span {p byte q : Nat} (token : ScalarExpression.SymbolAt text p byte q)
    (bounded : p ≤ text.length + 1) : p < q ∧ q ≤ text.length + 1 := by
  obtain ⟨same, present⟩ := ScalarExpression.symbolAt_iff.mp token
  rw [← same] at present ⊢
  exact ScalarExpression.symbol_bounds bounded present

theorem primary (atom : ScalarTraceGrammar text limit targetFirst targetAfter target Atom)
    (group : ScalarTraceGrammar text limit targetFirst targetAfter target Group) :
    ScalarTraceGrammar text limit targetFirst targetAfter target (PrimaryAt text Atom Group) where
  bounds := PrimaryAt.bounds atom.bounds group.bounds
  first := by
    intro p v source
    cases source with
    | atom _ item => exact atom.first item
    | grouped opening _ _ => have byte := opening.2.2.1; omega
  traverse := by
    intro p v source bounded last trace
    cases source with
    | atom _ item => exact atom.traverse item bounded last trace
    | grouped opening item closing =>
      have opened := symbol_span opening bounded
      have inner := group.bounds _ _ opened.2 item
      have closed := symbol_span closing inner.2
      dsimp only at last ⊢
      have afterOpen := trace.scalarSymbol opening (by unfold OrdinarySymbol; decide) bounded (by omega)
      obtain ⟨free, afterInner⟩ := group.traverse item opened.2 (by omega) afterOpen
      exact ⟨free, afterInner.scalarSymbol closing (by unfold OrdinarySymbol; decide) inner.2 last⟩

theorem factor (primary : ScalarTraceGrammar text limit targetFirst targetAfter target Primary) :
    ScalarTraceGrammar text limit targetFirst targetAfter target (FactorAt text Primary) where
  bounds := FactorAt.bounds primary.bounds
  first := by
    intro p v source
    cases source with
    | primary _ item => exact primary.first item
    | absolute word _ => obtain ⟨_, spelling⟩ := word.identifier; exact identifier_not_dot spelling
  traverse := by
    intro p v source bounded last trace
    cases source with
    | primary _ item => exact primary.traverse item bounded last trace
    | absolute word item =>
      obtain ⟨_, identifier⟩ := word.identifier
      have first := ScalarExpression.skip_bounds text p bounded
      have span := word.bounds
      have inner := primary.bounds _ _ span.2 item
      dsimp only at last ⊢
      have afterWord := (trace.identifier (by omega) rfl (Nat.ne_of_gt word.positive)
        identifier (by omega) (.ofByte (primary.first item))).2
      exact primary.traverse item span.2 last afterWord

theorem tail (child : ScalarTraceGrammar text limit targetFirst targetAfter target Operand)
    {level left result} (reading : TailAt text level Operand left result)
    (bounded : left.after ≤ text.length + 1) (last : result.after ≤ limit)
    (free : integerMentions target left.expression = false)
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter left.after) :
    integerMentions target result.expression = false ∧ ActualNameFreeTrace text limit targetFirst targetAfter result.after := by
  induction reading with
  | stop => exact ⟨free, trace⟩
  | next token item join rest ih =>
    have operator := ScalarExpression.binaryToken_bounds token.terminal
    have span := child.bounds _ _ operator.2.2 item
    have same := ScalarExpression.binary_result join
    have next := rest.bounds child.bounds (by omega)
    have afterOperator := trace.scalarOperator token.terminal bounded (by omega) (.ofByte (child.first item))
    obtain ⟨rightFree, afterRight⟩ := child.traverse item operator.2.2 (by omega) afterOperator
    apply ih (by omega) last (integerMentions_binary join free rightFree)
    rwa [same]

theorem term (primary : ScalarTraceGrammar text limit targetFirst targetAfter target Primary) :
    ScalarTraceGrammar text limit targetFirst targetAfter target (TermAt text Primary) where
  bounds := TermAt.bounds primary.bounds
  first := by
    intro p v source
    cases source with
    | term head _ => exact (factor primary).first head
  traverse := by
    intro p v source bounded last trace
    cases source with
    | term head rest =>
      have factors := factor primary
      have span := factors.bounds _ _ bounded head
      have finalSpan := rest.bounds factors.bounds span.2
      obtain ⟨free, afterHead⟩ := factors.traverse head bounded (by omega) trace
      exact tail factors rest span.2 last free afterHead

theorem signedTerm (primary : ScalarTraceGrammar text limit targetFirst targetAfter target Primary) (sign : Bool) :
    ScalarTraceGrammar text limit targetFirst targetAfter target (SignedTermAt text Primary sign) where
  bounds := SignedTermAt.bounds primary.bounds sign
  first := by
    intro p v source
    cases source with
    | ordinary _ _ _ item =>
      simpa only [show ScalarExpression.skip = QualifiedNames.skip from rfl, QualifiedNames.skip_idempotent]
        using (term primary).first item
    | minimum _ _ minus _ _ => omega
    | signed _ _ sign _ _ => change ScalarExpression.Sign _ at sign; rcases sign with plus | minus <;> omega
  traverse := by
    intro p v source bounded last trace
    have first := ScalarExpression.skip_bounds text p bounded
    cases source with
    | ordinary nonzero _ _ item =>
      have terms := term primary
      have span := terms.bounds _ _ first.2 item
      exact terms.traverse item first.2 last (trace.skipped nonzero (by change ScalarExpression.skip text p < limit; omega) bounded)
    | minimum nonzero within minus number _ =>
      have numberSpan := ScalarLiteral.integer_bounds number
      have start := ScalarExpression.skip_bounds text (ScalarExpression.skip text p + 1) (by omega)
      dsimp only at last ⊢
      have signed := trace.scalarSymbol (⟨nonzero, within, minus, rfl⟩ : ScalarExpression.SymbolAt text p 45 _)
        (by unfold OrdinarySymbol; decide) bounded (by omega)
      exact ⟨rfl, signed.number (by omega) rfl number last⟩
    | signed nonzero within permitted _ item =>
      have terms := term primary
      have start := ScalarExpression.skip_bounds text (ScalarExpression.skip text p + 1) (by omega)
      have span := terms.bounds _ _ start.2 item
      change ScalarExpression.Sign _ at permitted
      simp only [ScalarExpression.unary] at last ⊢
      have atSign := trace.skipped nonzero (by change ScalarExpression.skip text p < limit; omega) bounded
      have signed := atSign.scalarSign (skipAt_idempotent _ _) permitted (by change ScalarExpression.skip text p < limit; omega)
      have atTerm := signed.skipped (by change ScalarExpression.skip text (ScalarExpression.skip text p + 1) ≠ 0; omega)
        (by change ScalarExpression.skip text (ScalarExpression.skip text p + 1) < limit; omega)
        (by change ScalarExpression.skip text p + 1 ≤ text.length + 1; omega)
      obtain ⟨free, afterTerm⟩ := terms.traverse item start.2 last atTerm
      refine ⟨?_, afterTerm⟩
      split <;> exact free

theorem expression (primary : ScalarTraceGrammar text limit targetFirst targetAfter target Primary) (sign : Bool) :
    ScalarTraceGrammar text limit targetFirst targetAfter target (ExpressionAt text Primary sign) where
  bounds := ExpressionAt.bounds primary.bounds sign
  first := by
    intro p v source
    cases source with
    | expression head _ => exact (signedTerm primary sign).first head
  traverse := by
    intro p v source bounded last trace
    cases source with
    | expression head rest =>
      have signed := signedTerm primary sign
      have terms := term primary
      have span := signed.bounds _ _ bounded head
      have tailSpan := rest.bounds terms.bounds span.2
      obtain ⟨free, afterHead⟩ := signed.traverse head bounded (by omega) trace
      exact tail terms rest span.2 last free afterHead

theorem nested {Mode : Type} {Atoms : AtomGrammar Mode}
    (leaf : ∀ Child, (∀ m, ScalarTraceGrammar text limit targetFirst targetAfter target (Child m)) →
      ∀ m, ScalarTraceGrammar text limit targetFirst targetAfter target (Atoms Child m))
    (depth : Nat) : ∀ mode sign,
      ScalarTraceGrammar text limit targetFirst targetAfter target (nestedDepth text Atoms depth mode sign) := by
  induction depth with
  | zero =>
    intro mode sign
    exact ⟨fun _ _ _ h => False.elim h, fun h => False.elim h, fun h => False.elim h⟩
  | succ depth ih =>
    intro mode sign
    exact expression (primary (leaf _ (fun m => ih m true) mode) (ih mode true)) sign

end ScalarTraceGrammar

theorem ActualNameFreeTrace.scalarSyntax {text : Source} {names : ScalarExpression.Environment}
    {maskFirst maskAfter position target limit targetFirst targetAfter : Nat}
    {allowSign : Bool} {value : ScalarExpression.Parsed}
    (trace : ActualNameFreeTrace text limit targetFirst targetAfter position)
    (source : ScalarExpression.SyntaxAt text names maskFirst maskAfter allowSign position value)
    (positionBound : position ≤ text.length + 1) (finishBound : value.after ≤ limit)
    (targetFound : ScalarExpression.lookup text names targetFirst targetAfter = target) :
    integerMentions target value.expression = false ∧
      ActualNameFreeTrace text limit targetFirst targetAfter value.after := by
  obtain ⟨depth, reading⟩ := source
  have atoms : ScalarTraceGrammar text limit targetFirst targetAfter target
      (ScalarExpression.AtomAt text names maskFirst maskAfter false) :=
    ⟨fun p v b h => ScalarExpression.atom_bounds b (ScalarExpression.atom_complete b h),
     atom_not_dot, fun source bound finish tr => tr.scalarAtom source bound finish targetFound⟩
  exact (ScalarTraceGrammar.nested (Atoms := fun _ (_ : Unit) => ScalarExpression.AtomAt text names maskFirst maskAfter false)
    (fun _ _ _ => atoms) depth () allowSign).traverse reading positionBound finishBound trace

end Silver.Predicate
