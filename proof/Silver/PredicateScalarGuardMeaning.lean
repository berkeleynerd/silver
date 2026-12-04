module

public import Silver.PredicateConditionAdmission
public import Silver.ScalarArrayGrammarSyntax
public import Silver.PredicateFlowInvariant

@[expose] public section

namespace Silver.Predicate
open Compose PathFacts

private theorem trivia_terminal {text rest : Source} (parsed : Trivia text rest) :
    triviaEnd rest = rest := by
  induction parsed with
  | eof => simp [triviaEnd]
  | stop c text space comment => simp [triviaEnd, space, comment]
  | space _ _ _ _ _ ih | comment _ _ _ _ _ ih => exact ih

private theorem skip_idempotent (text : Source) (position : Nat) :
    ScalarExpression.skip text (ScalarExpression.skip text position) =
      ScalarExpression.skip text position := by
  by_cases zero : ScalarExpression.skip text position = 0
  · rw [zero]; rfl
  · have positionNonzero : position ≠ 0 := by
      intro equal
      simp [ScalarExpression.skip, equal] at zero
    have equation : ScalarExpression.skip text position = Cursor.triviaPosition text position :=
      ite_eq_right positionNonzero
    calc
      ScalarExpression.skip text (ScalarExpression.skip text position) =
          Cursor.triviaPosition text (ScalarExpression.skip text position) := ite_eq_right zero
      _ = Cursor.triviaPosition text (Cursor.triviaPosition text position) := congrArg _ equation
      _ = Cursor.triviaPosition text position := by
        change Cursor.endPosition text (triviaEnd (Cursor.remaining text (Cursor.triviaPosition text position))) = _
        rw [Cursor.remaining_triviaPosition, trivia_terminal (trivia_complete _)]
        rfl
      _ = ScalarExpression.skip text position := equation.symm

private theorem lookup_zero_end (text : Source) (names : ScalarExpression.Environment) (first : Nat) :
    ScalarExpression.lookup text names first 0 = 0 := by
  unfold ScalarExpression.lookup
  cases names.length <;> simp [ScalarExpression.lookupFrom]

private theorem bareTarget_nonletter (text : Source) (context : ParseContext) (position after : Nat)
    (notLetter : Named.letter (Cursor.byteAt text (skipAt text position)) = false) :
    bareTarget text context position after = 0 := by
  have noName : QualifiedNames.nameAfter text (QualifiedNames.skip text position) = 0 := by
    change nameAfter text (skipAt text position) = 0
    simp [nameAfter, Named.identifierEnd, notLetter]
  have noReference : ScalarExpression.readReference text position = {} := by
    simp [ScalarExpression.readReference, QualifiedNames.read, noName]
  simp only [bareTarget, noReference]
  simp only [lookup_zero_end, ne_eq, not_true_eq_false, false_and, ↓reduceIte]

private theorem integer_first_digit {text : Source} {position value finish : Nat}
    (parsed : ScalarLiteral.IntegerAt text position value finish) :
    48 ≤ Cursor.byteAt text position ∧ Cursor.byteAt text position ≤ 57 := by
  have firstDigit : ∀ {v b f}, ScalarLiteral.MantissaAt text position v b f →
      ScalarLiteral.digitValue (Cursor.byteAt text position) < 10 := by
    intro v b f mantissa
    cases mantissa with
    | decimal leading _ | based leading _ _ _ _ => exact (ScalarLiteral.numeral_first_digit leading).2
  cases parsed with
  | literal number _ _ =>
    have digit := firstDigit number
    unfold ScalarLiteral.digitValue at digit
    split at digit
    · assumption
    · split at digit <;> first | omega | split at digit <;> omega

def guardTarget (context : ParseContext) : Integer.Expr → Nat
  | .name index => if context.analysis.refinable index then index else 0
  | _ => 0

private theorem guardTarget_binary {context : ParseContext} {left right combined : ScalarExpression.Parsed}
    {operator : Nat} (found : ScalarExpression.binary left right operator = some combined) :
    guardTarget context combined.expression = 0 := by
  unfold ScalarExpression.binary at found
  repeat' first | split at found | (cases found <;> rfl)

open ScalarExpression ScalarExpression.Precedence

/-- A source operand can refine a bare name only at its own end. A later
operator extends that end, so even a name at the start of a chain is no
longer a bare target. A primary cannot begin with a qualification dot. -/
structure GuardReading (text : Source) (ctx : ParseContext) (p : Nat) (v : ScalarExpression.Parsed) : Prop where
  target : bareTarget text ctx p v.after = guardTarget ctx v.expression
  later : ∀ after, v.after < after → bareTarget text ctx p after = 0
  notDot : Cursor.byteAt text (skip text p) ≠ 46

theorem GuardReading.nonletter {text ctx p} {v : ScalarExpression.Parsed} (zero : guardTarget ctx v.expression = 0)
    (letter : Named.letter (Cursor.byteAt text (skip text p)) = false)
    (notDot : Cursor.byteAt text (skip text p) ≠ 46) : GuardReading text ctx p v :=
  ⟨zero ▸ bareTarget_nonletter text ctx p _ letter,
    fun _ _ => bareTarget_nonletter text ctx p _ letter, notDot⟩

theorem GuardReading.of_skipped {text ctx p v} (source : GuardReading text ctx (skip text p) v) :
    GuardReading text ctx p v := by
  obtain ⟨target, later, dot⟩ := source
  have same : ∀ after, bareTarget text ctx (skip text p) after = bareTarget text ctx p after := by
    intro after
    have ref : readReference text (skip text p) = readReference text p := QualifiedNames.read_skipped text p
    unfold bareTarget
    rw [ref]
  exact ⟨(same _).symm.trans target, fun after h => (same _).symm.trans (later after h),
    by simpa only [skip_idempotent] using dot⟩

private theorem identifier_not_dot {text : Source} {p word after} (source : Named.IdentifierAt text p word after) :
    Cursor.byteAt text p ≠ 46 := by
  cases source with
  | identifier _ letter _ =>
    intro dot
    rw [dot] at letter
    contradiction

private theorem target_after_reference {text ctx p after} (beyond : (QualifiedNames.read text p).after < after) :
    bareTarget text ctx p after = 0 :=
  ite_eq_right fun found => (Nat.ne_of_lt beyond) found.2.1

theorem GuardReading.atom {text : Source} {ctx : ParseContext} {names : Environment}
    {maskFirst maskAfter p v} (size : ctx.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (same : ∀ first after qFirst qAfter, lookup text names first after qFirst qAfter =
      lookup text ctx.scalarNames first after qFirst qAfter)
    (source : AtomAt text names maskFirst maskAfter false p v) : GuardReading text ctx p v := by
  cases source with
  | unsigned _ _ _ number =>
    have digit := integer_first_digit number
    apply GuardReading.nonletter rfl _ (by omega)
    simp only [Named.letter, decide_eq_false_iff_not]
    omega
  | signed _ _ _ allowed _ => contradiction
  | @name reference index _ _ _ _ original found nonzero _ =>
    have read : QualifiedNames.read text p = reference :=
      (QualifiedNames.read_skipped text p).symm.trans (QualifiedNames.read_complete original)
    have lookup : ScalarExpression.lookup text ctx.scalarNames reference.first reference.after
        reference.qualifierFirst reference.qualifierAfter = index := by
      exact (same ..).symm.trans found
    have bounded : index ≤ ctx.scalarNames.length :=
      lookup ▸ ScalarExpression.lookup_bound text ctx.scalarNames reference.first reference.after
        reference.qualifierFirst reference.qualifierAfter
    refine ⟨?_, fun _ h => target_after_reference (read ▸ h), ?_⟩
    · simp only [bareTarget, readReference, read, lookup, nonzero, ne_eq, not_false_eq_true, true_and,
        guardTarget, ParseContext.analysis, ArrayViews.analysis, ArrayFlow.analysis, ArrayBindings.integerRefinability,
        ArrayBindings.refinability_scalar _ _ (Nat.le_trans bounded size), ScalarMetadata.analysis, ScalarMetadata.refinable,
        show 0 < index ∧ index ≤ ctx.scalarNames.length from ⟨Nat.pos_of_ne_zero nonzero, bounded⟩,
        decide_true, Bool.true_and]
    · cases original with
      | bare _ name _ | qualified _ name _ _ _ =>
        simpa only [show QualifiedNames.skip text (skip text p) = skip text p from skip_idempotent ..] using
          identifier_not_dot name

private theorem guard_atom {text : Source} {ctx : ParseContext} {facts : ActiveFlow}
    {maskFirst maskAfter p v} (size : ctx.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (source : AtomAt text (ctx.readingNames facts) maskFirst maskAfter false p v) : GuardReading text ctx p v :=
  GuardReading.atom size (fun first after qFirst qAfter =>
    ScalarMetadata.readingNames_lookup text ctx.scalarNames ctx.declarationCount facts first after qFirst qAfter) source

theorem GuardReading.delimited {text : Source} {ctx : ParseContext}
    {p firstAfter byte delimiter} {v : ScalarExpression.Parsed} {bytes : Source} (positive : skip text p ≠ 0)
    (name : Named.IdentifierAt text (skip text p) bytes firstAfter)
    (hiddenName : ScalarExpression.lookup text ctx.scalarNames (skip text p) firstAfter = 0)
    (symbol : SymbolAt text firstAfter byte delimiter) (apart : byte ≠ 46) (zero : guardTarget ctx v.expression = 0) :
    GuardReading text ctx p v := by
  have ref : readReference text p = ⟨skip text p, firstAfter, 0, 0⟩ := by
    have equation := reference_before_symbol positive name symbol apart
    change QualifiedNames.read text (QualifiedNames.skip text p) = _ at equation
    simpa only [readReference, QualifiedNames.read_skipped] using equation
  have never (after : Nat) : bareTarget text ctx p after = 0 := by
    simp only [bareTarget, ref]
    simp only [hiddenName, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  exact ⟨(never _).trans zero.symm, fun _ _ => never _, identifier_not_dot name⟩

private theorem guard_delimited {text : Source} {ctx : ParseContext} {facts : ActiveFlow}
    {p firstAfter byte delimiter} {v : ScalarExpression.Parsed} {bytes : Source} (positive : skip text p ≠ 0)
    (name : Named.IdentifierAt text (skip text p) bytes firstAfter)
    (hiddenName : ScalarExpression.lookup text (ctx.readingNames facts) (skip text p) firstAfter = 0)
    (symbol : SymbolAt text firstAfter byte delimiter) (apart : byte ≠ 46) (zero : guardTarget ctx v.expression = 0) :
    GuardReading text ctx p v :=
  GuardReading.delimited positive name (by simpa only [ParseContext.readingNames, ScalarMetadata.readingNames_lookup] using hiddenName) symbol apart zero

/-- A syntactic reference which did not select a scalar binding cannot
refine one, even if the remainder of its operand is a call or a subscript. -/
theorem GuardReading.unbound {text : Source} {ctx : ParseContext}
    {p : Nat} {ref : QualifiedNames.Reference} {v : ScalarExpression.Parsed}
    (source : QualifiedNames.At text p ref)
    (missing : ScalarExpression.lookup text ctx.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0)
    (zero : guardTarget ctx v.expression = 0) : GuardReading text ctx p v := by
  have read := QualifiedNames.read_complete source
  have never (finish : Nat) : bareTarget text ctx p finish = 0 := by
    simp only [bareTarget, readReference, read, missing, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
  refine ⟨(never _).trans zero.symm, fun after _ => never after, ?_⟩
  cases source with
  | bare _ name _ | qualified _ name _ _ _ => exact identifier_not_dot name

/-- After an absolute-value keyword the primary starts without a qualification
dot. Its end is strictly beyond the keyword's own original reference. -/
theorem GuardReading.after_abs {text : Source} {ctx : ParseContext} {p after : Nat} {v : ScalarExpression.Parsed}
    (word : WordAt text (skip text p) ("abs".toList.map Char.toNat) after) (advance : after < v.after)
    (notDot : Cursor.byteAt text (skip text after) ≠ 46) (zero : guardTarget ctx v.expression = 0) :
    GuardReading text ctx p v := by
  obtain ⟨bytes, name⟩ := word.identifier
  have simple : QualifiedNames.At text p ⟨skip text p, after, 0, 0⟩ :=
    .bare word.positive name (fun dot => notDot dot.2.2.1)
  have last := congrArg QualifiedNames.Reference.after (QualifiedNames.read_complete simple)
  exact ⟨(target_after_reference (last ▸ advance)).trans zero.symm,
    fun finish later => target_after_reference (last ▸ Nat.lt_trans advance later), identifier_not_dot name⟩

private theorem guard_tail {text : Source} {ctx : ParseContext} {p level Operand left result}
    (operand : SourceBounds text Operand) (source : TailAt text level Operand left result)
    (leftBound : left.after ≤ text.length + 1) (head : GuardReading text ctx p left) : GuardReading text ctx p result := by
  induction source with
  | stop => exact head
  | @next left right combined result after op read joined _ ih =>
    have token := binaryToken_bounds op.terminal
    have start := (skip_bounds text _ leftBound).1
    have finish := operand _ _ token.2.2 read
    have joinedAfter := binary_result joined
    have advanced : left.after < combined.after := by omega
    exact ih (by omega) ⟨(head.later _ advanced).trans (guardTarget_binary joined).symm,
      fun after beyond => head.later after (by omega), head.notDot⟩

theorem guard_signed {text : Source} {ctx : ParseContext} {p} {v : ScalarExpression.Parsed}
    (sign : AtLevel text (skip text p) .adding) (zero : guardTarget ctx v.expression = 0) : GuardReading text ctx p v := by
  rcases sign with plus | minus
  · exact GuardReading.nonletter zero (by rw [plus]; decide) (by rw [plus]; decide)
  · exact GuardReading.nonletter zero (by rw [minus]; decide) (by rw [minus]; decide)

private theorem guard_expression {text : Source} {ctx : ParseContext} {Primary : Nat → ScalarExpression.Parsed → Prop}
    (bounds : SourceBounds text Primary) (primary : ∀ p v, Primary p v → GuardReading text ctx p v)
    {sign p v} (source : Precedence.ExpressionAt text Primary sign p v) : GuardReading text ctx p v := by
  have factor : ∀ p v, FactorAt text Primary p v → GuardReading text ctx p v := by
    intro p v parsed
    cases parsed with
    | primary _ child => exact primary _ _ child
    | @absolute after value word child =>
      have key := word.bounds
      have operand := primary _ _ child
      have advances := (bounds _ _ key.2 child).1
      exact GuardReading.after_abs word advances operand.notDot rfl
  have term : ∀ p v, p ≤ text.length + 1 → TermAt text Primary p v → GuardReading text ctx p v := by
    rintro p v limit ⟨head, tail⟩
    exact guard_tail (FactorAt.bounds bounds) tail ((FactorAt.bounds bounds) _ _ limit head).2 (factor _ _ head)
  cases source with
  | expression head tail =>
    have first := SignedTermAt.bounds bounds _ _ _ (by
      apply Classical.byContradiction
      intro outside
      have empty : Cursor.remaining text p = [] := List.drop_eq_nil_of_le (by omega)
      have last : skip text p = text.length + 1 := by
        simp [skip, show p ≠ 0 by omega, Cursor.triviaPosition, empty, Cursor.endPosition, triviaEnd]
      cases head <;> omega) head
    apply guard_tail (TermAt.bounds bounds) tail first.2
    cases head with
    | ordinary _ within _ item => exact GuardReading.of_skipped (term _ _ (by omega) item)
    | minimum _ _ minus _ _ => exact guard_signed (Or.inr minus) rfl
    | signed _ _ hasSign _ _ =>
      apply guard_signed hasSign
      simp only [unary]
      split <;> rfl

private theorem guard_depth {Mode : Type} {text : Source} {ctx : ParseContext} {Atom : AtomGrammar Mode}
    (bounds : ∀ Child, (∀ m, SourceBounds text (Child m)) → ∀ m, SourceBounds text (Atom Child m))
    (leaf : ∀ Child m p v, Atom Child m p v → GuardReading text ctx p v)
    {depth mode sign p value} (parsed : nestedDepth text Atom depth mode sign p value) :
    bareTarget text ctx p value.after = guardTarget ctx value.expression := by
  cases depth with
  | zero => contradiction
  | succ depth =>
    have child := fun m => nestedDepth_bounds bounds depth m true
    apply GuardReading.target (guard_expression (PrimaryAt.bounds (bounds _ child mode) (child mode)) _ parsed)
    intro p v primary
    cases primary with
    | atom _ original => exact leaf _ _ _ _ original
    | grouped opening _ _ =>
      have byte := opening.2.2.1
      exact GuardReading.nonletter rfl (by rw [byte]; decide) (by rw [byte]; decide)

theorem syntax_bareTarget {text : Source} {context : ParseContext} {facts : ActiveFlow}
    {position maskFirst maskAfter : Nat} {allowSign : Bool} {value : ScalarExpression.Parsed}
    (size : context.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (parsed : SyntaxAt text (context.readingNames facts) maskFirst maskAfter allowSign position value) :
    bareTarget text context position value.after = guardTarget context value.expression := by
  obtain ⟨_, source⟩ := parsed
  exact guard_depth (Atom := fun _ (_ : Unit) => AtomAt text (context.readingNames facts) maskFirst maskAfter false)
    (fun _ _ _ _ _ bound atom => atom_bounds bound (atom_complete bound atom))
    (fun _ _ _ _ atom => guard_atom size atom) source

theorem sourceSyntax_bareTarget {text : Source} {context : ParseContext} {facts : ActiveFlow}
    {position maskFirst maskAfter : Nat} {mode : ArrayReadMode} {allowSign : Bool} {value : ScalarExpression.Parsed}
    (size : context.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (parsed : ArrayGrammar.SourceAt text (context.readingNames facts)
      context.arrayTable maskFirst maskAfter mode allowSign position value) :
    bareTarget text context position value.after = guardTarget context value.expression := by
  obtain ⟨_, source⟩ := parsed
  refine guard_depth (fun _ child => ArrayGrammar.tableAtom_source_bounds child) ?_ source
  intro _ mode p v atom
  cases atom with
  | ordinary _ _ source => exact GuardReading.of_skipped (guard_atom size source)
  | shape _ _ _ reading =>
    cases reading with
    | read positive spelling scalar _ _ tick _ _ _ =>
      exact guard_delimited positive spelling scalar tick (by decide) rfl
  | indexed nonzero _ _ _ _ spelling scalar _ _ _ _ _ _ opening _ _ _ =>
    exact guard_delimited nonzero spelling scalar opening (by decide) rfl

theorem inferred_staticness {names : ScalarExpression.Environment} {arrays : ArrayBindings.Metadata}
    {initials : ArrayBindings.Initials} {elaborating : Bool} {expression : Integer.Expr}
    {bounds : Integer.Interval} (found : expression.infer (ArrayBindings.ranges arrays initials elaborating (ScalarExpression.ranges names)) = some bounds) :
    ScalarExpression.isStatic names expression = expression.isStatic (ScalarMetadata.staticness names) := by
  induction expression generalizing bounds with
  | literal _ | snapshot _ | indexed _ _ => rfl
  | name index =>
      simp only [Integer.Expr.infer, Option.bind_eq_some_iff] at found
      obtain ⟨interval, present, _⟩ := found
      have positive : 0 < index := by
        by_cases positive : 0 < index
        · exact positive
        · have zero : index = 0 := by omega
          subst index
          rw [ArrayBindings.ranges_scalar arrays initials elaborating _ (by decide)] at present
          simp [ScalarExpression.ranges] at present
      by_cases bounded : index ≤ names.length
      · simp [ScalarExpression.isStatic, Integer.Expr.isStatic, ScalarMetadata.staticness, positive, bounded]
      · have outside : names.length ≤ index - 1 := by omega
        simp [ScalarExpression.isStatic, Integer.Expr.isStatic, ScalarMetadata.staticness,
          bounded, ScalarExpression.binding, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none outside, ScalarExpression.emptyBinding]
  | positive value ih | parenthesized value ih => exact ih found
  | negative value ih | absolute value ih =>
      simp only [Integer.Expr.infer, Option.bind_eq_some_iff] at found
      obtain ⟨interval, inferred, _⟩ := found
      exact ih inferred
  | add left right ihl ihr | subtract left right ihl ihr | multiply left right ihl ihr
  | divide left right ihl ihr | modulo left right ihl ihr | remainder left right ihl ihr =>
      simp only [Integer.Expr.infer, Option.bind_eq_some_iff] at found
      obtain ⟨a, l, b, r, _⟩ := found
      simp only [ScalarExpression.isStatic, Integer.Expr.isStatic, ihl l, ihr r]

theorem scalarAt_staticness {text : Source} {context : ParseContext} {facts : ActiveFlow} {initials : ArrayBindings.Initials}
    {position : Nat} {expression : Integer.Expr} {result : ScalarExpression.Result}
    (parsed : ScalarExpression.ArrayGrammar.At (arrays := context.arrayTable) (initials := initials) (elaborating := context.elaborating) text (context.readingNames facts) position expression result) :
    result.isStatic = expression.isStatic context.analysis.static := by
  rw [parsed.staticValue, inferred_staticness parsed.inferred]
  simp only [ParseContext.readingNames, ScalarMetadata.readingNames_staticness]
  rfl

theorem guardTarget_nonzero {context : ParseContext} {expression : Integer.Expr}
    (nonzero : guardTarget context expression ≠ 0) :
    expression = .name (guardTarget context expression) := by
  cases expression <;> simp only [guardTarget] at nonzero ⊢ <;> try contradiction
  split at nonzero
  · rename_i refinable
    simp only [refinable, ↓reduceIte]
  · contradiction

theorem guardCandidate_target (context : ParseContext) (left right : Integer.Expr) (bounds : Integer.Interval) :
    Integer.guardCandidate context.analysis left right bounds =
      if guardTarget context left ≠ 0 ∧ right.isStatic context.analysis.static = true ∧
          bounds.lower = bounds.upper
      then some (guardTarget context left, bounds.lower) else none := by
  cases left <;> simp only [Integer.guardCandidate, guardTarget] <;> try simp
  rename_i index
  by_cases refinable : context.analysis.refinable index = true
  · have positive : 0 < index := by
      change ArrayBindings.refinability (ArrayBindings.integerNames (ArrayBindings.viewNames context.arrayNames))
        (ScalarMetadata.refinable context.scalarNames context.declarationCount) index = true at refinable
      unfold ArrayBindings.refinability at refinable
      split at refinable
      · contradiction
      · simp only [ScalarMetadata.refinable, Bool.and_eq_true, decide_eq_true_eq] at refinable
        exact refinable.1.1
    simp [refinable, show index ≠ 0 by omega]
  · simp [refinable]

theorem guardTarget_bound (context : ParseContext) (expression : Integer.Expr) :
    guardTarget context expression ≤ context.scalarNames.length := by
  cases expression <;> simp only [guardTarget] <;> try omega
  split
  · rename_i refinable
    change ArrayBindings.refinability (ArrayBindings.integerNames (ArrayBindings.viewNames context.arrayNames))
      (ScalarMetadata.refinable context.scalarNames context.declarationCount) _ = true at refinable
    unfold ArrayBindings.refinability at refinable
    split at refinable
    · contradiction
    · simp only [ScalarMetadata.refinable, Bool.and_eq_true, decide_eq_true_eq] at refinable
      exact refinable.1.2
  · omega

theorem scalarCondition_outcome_model {text : Source} {context : ParseContext} {facts : ActiveFlow} {initials : ArrayBindings.Initials}
    {position rightPosition : Nat} {left right : Integer.Expr}
    {leftResult rightResult : ScalarExpression.Result} {operator : Comparison}
    (size : context.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (compatible : ScalarMetadata.OverlayCompatible context.scalarNames context.declarationCount facts)
    (leftRead : ScalarExpression.ArrayGrammar.At (arrays := context.arrayTable) (initials := initials) (elaborating := context.elaborating) text (context.readingNames facts) position left leftResult)
    (rightRead : ScalarExpression.ArrayGrammar.At (arrays := context.arrayTable) (initials := initials) (elaborating := context.elaborating) text (context.readingNames facts) rightPosition right rightResult)
    (truth : Bool) :
    context.flow (if truth then (scalarCondition text context position rightPosition facts leftResult rightResult operator).whenTrue
      else (scalarCondition text context position rightPosition facts leftResult rightResult operator).whenFalse) initials =
      (Condition.scalarCompare operator.toInteger left right).refine context.names.shape context.analysis (context.flow facts initials) truth := by
  have ranges := context.reading_ranges compatible initials
  have l := leftRead.inferred
  have r := rightRead.inferred
  change _ = some _ at l r
  rw [show context.arrayTable.items = context.arrayNames from rfl, ranges] at l r
  have leftTarget := sourceSyntax_bareTarget size leftRead.source
  have rightTarget := sourceSyntax_bareTarget size rightRead.source
  have leftStatic := scalarAt_staticness leftRead
  have rightStatic := scalarAt_staticness rightRead
  have selected : (if truth then (scalarCondition text context position rightPosition facts leftResult rightResult operator).whenTrue
      else (scalarCondition text context position rightPosition facts leftResult rightResult operator).whenFalse) =
      facts.refine
        (if guardTarget context left ≠ 0 ∧ right.isStatic context.analysis.static = true ∧ rightResult.bounds.lower = rightResult.bounds.upper
          then guardTarget context left
          else if guardTarget context right ≠ 0 ∧ left.isStatic context.analysis.static = true ∧ leftResult.bounds.lower = leftResult.bounds.upper
          then guardTarget context right else 0)
        (if guardTarget context left ≠ 0 ∧ right.isStatic context.analysis.static = true ∧ rightResult.bounds.lower = rightResult.bounds.upper
          then operator.toInteger else operator.toInteger.swap)
        (if guardTarget context left ≠ 0 ∧ right.isStatic context.analysis.static = true ∧ rightResult.bounds.lower = rightResult.bounds.upper
          then rightResult.bounds.lower else leftResult.bounds.lower) truth := by
    cases truth <;> simp only [scalarCondition, Bool.false_eq_true, ↓reduceIte,
      leftTarget, rightTarget, leftStatic, rightStatic]
  rw [selected, ParseContext.flow_refine (initials := initials)]
  case low =>
    split
    · exact Nat.le_trans (guardTarget_bound context left) size
    · split
      · exact Nat.le_trans (guardTarget_bound context right) size
      · exact Nat.zero_le _
  simp only [Condition.refine, Integer.refineComparison, l, r,
    guardCandidate_target]
  by_cases chooseLeft : guardTarget context left ≠ 0 ∧ right.isStatic context.analysis.static = true ∧
      rightResult.bounds.lower = rightResult.bounds.upper
  · simp only [ite_eq_left chooseLeft]
    rfl
  · by_cases chooseRight : guardTarget context right ≠ 0 ∧ left.isStatic context.analysis.static = true ∧
        leftResult.bounds.lower = leftResult.bounds.upper
    · simp only [ite_eq_right chooseLeft, ite_eq_left chooseRight]
      rfl
    · simp only [chooseLeft, chooseRight, ↓reduceIte, Integer.Ranges.refineName,
        ParseContext.flow,
        ArrayBindings.viewRanges_scalar _ _ _ _ (show 0 ≤ ArrayBindings.scalarLimit by decide),
        ActiveFlow.model, ActiveFlow.ranges, ↓reduceIte]

theorem scalarCondition_whenTrue_model {text : Source} {context : ParseContext} {facts : ActiveFlow} {initials : ArrayBindings.Initials}
    {position rightPosition : Nat} {left right : Integer.Expr}
    {leftResult rightResult : ScalarExpression.Result} {operator : Comparison}
    (size : context.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (compatible : ScalarMetadata.OverlayCompatible context.scalarNames context.declarationCount facts)
    (leftRead : ScalarExpression.ArrayGrammar.At (arrays := context.arrayTable) (initials := initials) (elaborating := context.elaborating) text (context.readingNames facts) position left leftResult)
    (rightRead : ScalarExpression.ArrayGrammar.At (arrays := context.arrayTable) (initials := initials) (elaborating := context.elaborating) text (context.readingNames facts) rightPosition right rightResult) :
    context.flow (scalarCondition text context position rightPosition facts leftResult rightResult operator).whenTrue initials =
      (Condition.scalarCompare operator.toInteger left right).refine context.names.shape context.analysis (context.flow facts initials) true :=
  scalarCondition_outcome_model size compatible leftRead rightRead true

theorem scalarCondition_whenFalse_model {text : Source} {context : ParseContext} {facts : ActiveFlow} {initials : ArrayBindings.Initials}
    {position rightPosition : Nat} {left right : Integer.Expr}
    {leftResult rightResult : ScalarExpression.Result} {operator : Comparison}
    (size : context.scalarNames.length ≤ ArrayBindings.scalarLimit)
    (compatible : ScalarMetadata.OverlayCompatible context.scalarNames context.declarationCount facts)
    (leftRead : ScalarExpression.ArrayGrammar.At (arrays := context.arrayTable) (initials := initials) (elaborating := context.elaborating) text (context.readingNames facts) position left leftResult)
    (rightRead : ScalarExpression.ArrayGrammar.At (arrays := context.arrayTable) (initials := initials) (elaborating := context.elaborating) text (context.readingNames facts) rightPosition right rightResult) :
    context.flow (scalarCondition text context position rightPosition facts leftResult rightResult operator).whenFalse initials =
      (Condition.scalarCompare operator.toInteger left right).refine context.names.shape context.analysis (context.flow facts initials) false :=
  scalarCondition_outcome_model size compatible leftRead rightRead false

end Silver.Predicate
