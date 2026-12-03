module

public import Silver.ScalarCallMixedClassification
public import Silver.ScalarExpressionAdmission
public import Silver.ProcedureNameIdentifierWords
public import Silver.ComposeNameBridge

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls.Classifier
open ScalarExpression ScalarExpression.Precedence Occurrence Occurrence.Mixed GroupScan

/-- A scalar selected in a package declaration has a bare source reference.
Its declared spelling excludes the reserved words tested by the group scan. -/
def ScalarNames (text : Source) (names : ScalarExpression.Environment) : Prop :=
  ∀ {p ref}, QualifiedNames.At text p ref →
    ScalarExpression.lookup text names ref.first ref.after ref.qualifierFirst ref.qualifierAfter ≠ 0 →
    ref.qualifierFirst = 0 ∧ logicalWord text ref.first ref.after = false

private theorem resolved_row {text : Source} {names : ScalarExpression.Environment} {first after qf qa : Nat}
    (n : Nat) (bound : n ≤ names.length) (found : ScalarExpression.lookupFrom text names first after n qf qa ≠ 0) :
    ∃ row ∈ names, Named.equalName text row.first row.after first after = true ∧
      QualifiedNames.qualifierMatches text row.qualifierFirst row.qualifierAfter qf qa = true := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [ScalarExpression.lookupFrom] at found
    split at found
    · contradiction
    · split at found
      · rename_i matchRow
        have member : ScalarExpression.binding names (n + 1) ∈ names := by
          simp only [ScalarExpression.binding, Nat.add_one_sub_one, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : n < names.length), Option.getD_some]
          exact List.getElem_mem ..
        exact ⟨_, member, Bool.and_eq_true_iff.mp matchRow⟩
      · exact ih (by omega) found

theorem nameIs_of_equalName {text word : Source} {a b c d : Nat}
    (same : Named.equalName text a b c d = true) (spells : Named.nameIs text c d word = true) :
    Named.nameIs text a b word = true := by
  simp only [Named.equalName, Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at same spells ⊢
  refine ⟨same.1.trans spells.1, fun i => ?_⟩
  exact (same.2 ⟨i.val, by have := same.1; have := spells.1; omega⟩).trans (spells.2 i)

/-- Recover the lookup premise from fields of actual declaration rows. An
unsuccessful lookup imposes no restriction on arbitrary source references. -/
theorem scalarNames_of_rows {text : Source} {names : ScalarExpression.Environment}
    (rows : ∀ row ∈ names, row.qualifierFirst = 0 ∧ Named.forbiddenName text row.first row.after = false) :
    ScalarNames text names := by
  intro p ref _ found
  obtain ⟨row, member, spelled, qualifier⟩ := resolved_row names.length (Nat.le_refl _) found
  obtain ⟨bare, allowed⟩ := rows row member
  have first : ref.qualifierFirst = 0 := by
    by_cases bareRef : ref.qualifierFirst = 0
    · exact bareRef
    · simp [QualifiedNames.qualifierMatches, bareRef, bare] at qualifier
  refine ⟨first, Bool.eq_false_iff.mpr ?_⟩
  intro marked
  obtain ⟨word, reserved, matching⟩ := List.any_eq_true.mp marked
  have forbidden : word ∈ Named.forbiddenSpellings := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at reserved
    rcases reserved with rfl | rfl | rfl | rfl <;> decide
  have used : Named.forbiddenName text row.first row.after = true :=
    List.any_eq_true.mpr ⟨word.toList.map Char.toNat, List.mem_map.mpr ⟨word, forbidden, rfl⟩, nameIs_of_equalName spelled matching⟩
  simp [allowed] at used

/-- A balanced stretch of actual group-scanner tokens. A numeral may produce
several ordinary tokens, including an identifier inside a based numeral. -/
private inductive Span (text : Source) : Nat → Nat → Prop
  | empty (p) : Span text p p
  | usual {p q} : nextToken text p = some (q, .ordinary) → Span text p q
  | rebase {p q r} : skip text p = skip text q → Span text q r → Span text p r
  | append {p q r} : Span text p q → Span text q r → Span text p r
  | group {p q r s} : nextToken text p = some (q, .opening) → Span text q r →
      nextToken text r = some (s, .closing) → Span text p s

private theorem next_rebase {text : Source} {p q : Nat} (same : skip text p = skip text q) :
    nextToken text p = nextToken text q := by
  change Compose.skipAt text p = Compose.skipAt text q at same
  simp only [nextToken, same]

private theorem advance_rebase (state : CursorState) (p after : Nat) (token : GroupScan.Token) :
    advance {state with position := p} .booleanOperator after token =
      advance state .booleanOperator after token := by cases state; cases token <;> rfl

private theorem reading_rebase {result : Bool} {text : Source} {state : CursorState} {p : Nat}
    (same : skip text state.position = skip text p)
    (found : Reading text .booleanOperator {state with position := p} result) :
    Reading text .booleanOperator state result := by
  cases found with
  | endOfSource stopped => exact .endOfSource ((next_rebase same).trans stopped)
  | matched emitted done => exact .matched ((next_rebase same).trans emitted) (by simpa only [advance_rebase] using done)
  | skipped emitted moved tail => exact .skipped ((next_rebase same).trans emitted) (by simpa only [advance_rebase] using moved) tail

private theorem close_nested {result : Bool} {text : Source} {r s : Nat} {st : CursorState}
    (closed : nextToken text r = some (s, .closing)) (pos : st.position = r)
    (height : 0 < st.leading + st.nested)
    (next : ∀ last : CursorState, last.position = s → last.leading + last.nested + 1 = st.leading + st.nested →
      Reading text .booleanOperator last result) : Reading text .booleanOperator st result := by
  rw [← pos] at closed
  by_cases inner : st.nested > 0
  · refine .skipped closed (by simp only [advance, inner, ↓reduceIte]; rfl) (next _ rfl (by dsimp; omega))
  · have leading : 0 < st.leading := by omega
    refine .skipped closed (by simp only [advance, inner, leading, ↓reduceIte]; rfl) (next _ rfl (by dsimp; omega))

private theorem Span.reading {result : Bool} {text : Source} {p q : Nat} (span : Span text p q) (st : CursorState)
    (pos : st.position = p)
    (next : ∀ last : CursorState, last.position = q → last.leading + last.nested = st.leading + st.nested →
      Reading text .booleanOperator last result) : Reading text .booleanOperator st result := by
  induction span generalizing st with
  | empty => exact next st pos rfl
  | @usual p q token =>
    exact .skipped (pos ▸ token) rfl (next {st with position := q, atStart := false} rfl rfl)
  | @rebase p q r same _ ih =>
    apply reading_rebase (p := q) (pos ▸ same)
    exact ih {st with position := q} rfl next
  | append _ _ left right =>
    exact left st pos fun middle atMiddle depth => right middle atMiddle fun last atLast same =>
      next last atLast (same.trans depth)
  | @group p q r s opened inner closed ih =>
    have child (first : CursorState) (start : first.position = q)
        (higher : first.leading + first.nested = st.leading + st.nested + 1) :
        Reading text .booleanOperator first result := by
      apply ih first start
      intro middle atMiddle eqDepth
      exact close_nested closed atMiddle (by omega) fun last atLast depth => next last atLast (by omega)
    by_cases leading : st.atStart = true
    · refine .skipped (pos ▸ opened) (by simp [advance, leading]; rfl) (child _ rfl (by dsimp; omega))
    · refine .skipped (pos ▸ opened) (by simp [advance, leading]; rfl) (child _ rfl (by dsimp; omega))

private theorem scalar_group_unmarked {text : Source} {p q close : Nat} (bounded : p ≤ text.length + 1)
    (body : Span text p q) (closed : nextToken text q = some (close, .closing)) :
    contains text p .booleanOperator = false := by
  rw [contains, dite_eq_left bounded]
  apply (run_iff bounded false).mpr
  apply body.reading _ rfl
  intro st pos depth
  have zeroL : st.leading = 0 := by dsimp at depth; omega
  have zeroN : st.nested = 0 := by dsimp at depth; omega
  exact .matched (pos ▸ closed) (by simp [advance, zeroN, zeroL])

private theorem opening_token {text : Source} {p q : Nat} (opened : SymbolAt text p 40 q) :
    nextToken text p = some (q, .opening) := by
  change Compose.skipAt text p ≠ 0 ∧ Compose.skipAt text p ≤ text.length ∧
    Cursor.byteAt text (Compose.skipAt text p) = 40 ∧ q = Compose.skipAt text p + 1 at opened
  simp [nextToken, opened.1, Nat.not_lt.mpr opened.2.1, opened.2.2.1, opened.2.2.2]

private theorem closing_token {text : Source} {p q : Nat} (closed : SymbolAt text p 41 q) :
    nextToken text p = some (q, .closing) := by
  change Compose.skipAt text p ≠ 0 ∧ Compose.skipAt text p ≤ text.length ∧
    Cursor.byteAt text (Compose.skipAt text p) = 41 ∧ q = Compose.skipAt text p + 1 at closed
  simp [nextToken, closed.1, Nat.not_lt.mpr closed.2.1, closed.2.2.1, closed.2.2.2]

private theorem symbol_token {text : Source} {p : Nat} (positive : skip text p ≠ 0) (within : skip text p ≤ text.length)
    (byte : Cursor.byteAt text (skip text p) = 43 ∨ Cursor.byteAt text (skip text p) = 45 ∨
      Cursor.byteAt text (skip text p) = 42 ∨ Cursor.byteAt text (skip text p) = 47) :
    Span text p (skip text p + 1) := by
  apply Span.usual
  change Compose.skipAt text p ≠ 0 at positive
  change Compose.skipAt text p ≤ text.length at within
  rcases byte with eq | eq | eq | eq <;> change Cursor.byteAt text (Compose.skipAt text p) = _ at eq <;>
    simp [nextToken, positive, Nat.not_lt.mpr within, eq, Named.letter] <;> rfl

private abbrev LiteralByte (c : Nat) : Prop :=
  (48 ≤ c ∧ c ≤ 57) ∨ (65 ≤ c ∧ c ≤ 70) ∨ (97 ≤ c ∧ c ≤ 102) ∨ c = 95 ∨ c = 35 ∨ c = 58 ∨ c = 43

private abbrev LiteralBytes (text : Source) (p q : Nat) : Prop :=
  ∀ i, p ≤ i → i < q → LiteralByte (Cursor.byteAt text i)

private theorem digits_bytes {text : Source} {b p v need n q}
    (digits : ScalarLiteral.DigitsAt text b p v need n q) (base : b ≤ 16) : LiteralBytes text p q := by
  induction digits with
  | ending endPos _ | stopped _ _ _ _ => intro i lo hi; omega
  | @digit p v n q need within digit _ _ ih =>
    intro i lo hi
    by_cases eq : i = p
    · subst i
      simp only [ScalarLiteral.digitValue] at digit
      split at digit <;> rename_i first
      · exact Or.inl first
      · split at digit <;> rename_i second
        · exact Or.inr (Or.inl second)
        · split at digit <;> rename_i third
          · exact Or.inr (Or.inr (Or.inl third))
          · omega
    · exact ih i (by omega) hi
  | @separator p v n q _ byte _ _ ih =>
    intro i lo hi
    by_cases eq : i = p
    · subst i; exact Or.inr (Or.inr (Or.inr (Or.inl byte)))
    · exact ih i (by omega) hi

private theorem numeral_bytes {text : Source} {b p v q} (n : ScalarLiteral.NumeralAt text b p v q) : LiteralBytes text p q :=
  digits_bytes n.2.2.2 n.2.2.1

private theorem mantissa_bytes {text : Source} {p v b q} (m : ScalarLiteral.MantissaAt text p v b q) :
    LiteralBytes text p q := by
  cases m with
  | decimal n _ => exact numeral_bytes n
  | @based b v headEnd digitsEnd head delim number _ same =>
    intro i lo hi
    by_cases before : i < headEnd
    · exact numeral_bytes head i lo before
    · by_cases atHead : i = headEnd
      · subst i; rcases delim.2.1 with mark | mark <;> rw [mark] <;> decide
      · by_cases inner : i < digitsEnd
        · exact numeral_bytes number i (by omega) inner
        · have atEnd : i = digitsEnd := by omega
          subst i; rcases delim.2.1 with mark | mark <;> rw [same, mark] <;> decide

private theorem integer_bytes {text : Source} {p v q} (integer : ScalarLiteral.IntegerAt text p v q) :
    LiteralBytes text p q ∧ ¬ (q ≤ text.length ∧ identifierCharacter (Cursor.byteAt text q) = true) := by
  cases integer with
  | @literal n v q mant pow bound =>
    refine ⟨?_, bound⟩
    cases pow with
    | unchanged => exact mantissa_bytes mant
    | @exponent power finish marker expo _ _ =>
      intro i lo hi
      by_cases before : i < n.after
      · exact mantissa_bytes mant i lo before
      · by_cases eq : i = n.after
        · subst i; rcases marker.2 with e | e <;> rw [e] <;> decide
        · cases expo with
          | unsigned num => exact numeral_bytes num i (by omega) hi
          | positive _ plus num =>
            by_cases sign : i = n.after + 1
            · subst i; rw [plus]; decide
            · exact numeral_bytes num i (by omega) hi

private theorem identifier_tail_inside {text bytes : Source} {p last : Nat} {prev : Bool}
    (id : Named.IdentifierTail text p prev bytes last) {i : Nat} (lo : p ≤ i) (hi : i < last) :
    i ≤ text.length ∧ identifierCharacter (Cursor.byteAt text i) = true := by
  induction id with
  | stop => omega
  | @character p _ _ _ valid char _ _ ih =>
    by_cases eq : p = i
    · subst i; exact ⟨valid, char⟩
    · exact ih (by omega) hi

private theorem identifier_inside {text bytes : Source} {p last i : Nat}
    (id : Named.IdentifierAt text p bytes last) (lo : p ≤ i) (hi : i < last) :
    i ≤ text.length ∧ identifierCharacter (Cursor.byteAt text i) = true := by
  cases id with
  | identifier valid letter tail =>
    by_cases eq : p = i
    · subst i
      simp only [Named.letter, decide_eq_true_eq] at letter
      exact ⟨valid, by simp only [identifierCharacter, decide_eq_true_eq]; omega⟩
    · exact identifier_tail_inside tail (by omega) hi

private theorem lower_literal_byte {c : Nat} (h : LiteralByte c) : LiteralByte (lowercase c) := by
  unfold lowercase
  split <;> unfold LiteralByte at * <;> omega

private theorem literal_word {text : Source} {first last : Nat} (bytes : LiteralBytes text first last) :
    logicalWord text first last = false := by
  have exclude (word : String) (i : Nat) (inside : i < (word.toList.map Char.toNat).length)
      (bad : ¬ LiteralByte ((word.toList.map Char.toNat)[i])) :
      Named.nameIs text first last (word.toList.map Char.toNat) = false := by
    apply Bool.eq_false_iff.mpr
    intro matched
    simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at matched
    have eq := matched.2 ⟨i, inside⟩
    apply bad
    rw [← eq]
    exact lower_literal_byte (bytes _ (by omega) (by have len := matched.1; omega))
  have a := exclude "and" 1 (by decide) (by decide)
  have o := exclude "or" 0 (by decide) (by decide)
  have x := exclude "xor" 0 (by decide) (by decide)
  have n := exclude "not" 0 (by decide) (by decide)
  simp only [logicalWord, List.any_cons, List.any_nil, a, o, x, n, Bool.or_self]

private theorem literal_skip {text : Source} {p : Nat} (positive : 0 < p) (bound : p ≤ text.length)
    (byte : LiteralByte (Cursor.byteAt text p)) : skip text p = p := by
  have space : whitespace (Cursor.byteAt text p) = false := by
    simp only [whitespace, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    unfold LiteralByte at byte
    omega
  have minus : Cursor.byteAt text p ≠ 45 := by unfold LiteralByte at byte; omega
  rw [skip, ite_eq_right (Nat.ne_of_gt positive), Cursor.triviaPosition_equation _ _ positive (by omega)]
  simp [Nat.not_lt.mpr bound, space, minus]

private theorem literal_token {text : Source} {p last : Nat} (positive : 0 < p) (lt : p < last)
    (bound : last ≤ text.length + 1) (bytes : LiteralBytes text p last)
    (boundary : ¬ (last ≤ text.length ∧ identifierCharacter (Cursor.byteAt text last) = true)) :
    ∃ q, p < q ∧ q ≤ last ∧ nextToken text p = some (q, .ordinary) := by
  have byte := bytes p (Nat.le_refl _) lt
  have here : Compose.skipAt text p = p := literal_skip positive (by omega) byte
  have nz : p ≠ 0 := Nat.ne_of_gt positive
  have inside : ¬ text.length < p := by omega
  have specials : ∀ c, c = 34 ∨ c = 39 ∨ c = 40 ∨ c = 41 ∨ c = 61 ∨ c = 60 ∨ c = 62 ∨ c = 46 →
      Cursor.byteAt text p ≠ c := by intro c eq; unfold LiteralByte at byte; omega
  simp only [nextToken, here, nz, inside, or_self, ↓reduceIte,
    specials 34 (by decide), specials 39 (by decide), specials 40 (by decide), specials 41 (by decide),
    specials 61 (by decide), specials 60 (by decide), specials 62 (by decide), specials 46 (by decide), false_and]
  split
  · split
    · exact ⟨p + 1, by omega, by omega, rfl⟩
    · rename_i present
      have identified : Named.identifierEnd text p ≠ 0 := by simpa [Compose.nameAfter, nz] using present
      obtain ⟨word, id⟩ := Named.identifierEnd_sound text p identified
      have advances := (Named.identifier_bounds id).2.2.1
      have limited : Named.identifierEnd text p ≤ last := by
        apply Nat.le_of_not_gt
        intro crossed
        exact boundary (identifier_inside id (by omega) crossed)
      have clear := literal_word (text := text) (first := p) (last := Named.identifierEnd text p)
        (fun i lo hi => bytes i lo (by omega))
      exact ⟨_, advances, limited, by simp [Compose.nameAfter, nz, clear]⟩
  · exact ⟨p + 1, by omega, by omega, rfl⟩

private theorem literal_walk {text : Source} {p last : Nat} (positive : 0 < p) (ordered : p ≤ last)
    (bound : last ≤ text.length + 1) (bytes : LiteralBytes text p last)
    (boundary : ¬ (last ≤ text.length ∧ identifierCharacter (Cursor.byteAt text last) = true)) : Span text p last := by
  by_cases eq : p = last
  · subst last; exact .empty _
  · obtain ⟨q, adv, limit, token⟩ := literal_token positive (by omega) bound bytes boundary
    exact .append (.usual token) (literal_walk (by omega) limit bound (fun i lo hi => bytes i (by omega) hi) boundary)
termination_by last - p

private theorem numeral_span {text : Source} {p v q : Nat} (positive : skip text p ≠ 0)
    (num : ScalarLiteral.IntegerAt text (skip text p) v q) : Span text p q := by
  have bounds := ScalarLiteral.integer_bounds num
  have source := integer_bytes num
  apply Span.rebase (q := skip text p) (QualifiedNames.skip_idempotent text p).symm
  exact literal_walk (Nat.pos_of_ne_zero positive) (Nat.le_of_lt bounds.1) bounds.2.1 source.1 source.2

private theorem identifier_token {text bytes : Source} {p q : Nat} (positive : skip text p ≠ 0)
    (named : Named.IdentifierAt text (skip text p) bytes q) (word : logicalWord text (skip text p) q = false) :
    nextToken text p = some (q, .ordinary) := by
  have source := named
  cases source with
  | identifier bound letter tail =>
    change Compose.skipAt text p ≠ 0 at positive
    change Compose.skipAt text p ≤ text.length at bound
    change Named.letter (Cursor.byteAt text (Compose.skipAt text p)) = true at letter
    change logicalWord text (Compose.skipAt text p) q = false at word
    have low : ∀ i, i < 65 → Cursor.byteAt text (Compose.skipAt text p) ≠ i := by
      simp only [Named.letter, decide_eq_true_eq] at letter
      intro i hi; omega
    have finish : Compose.nameAfter text (Compose.skipAt text p) = q :=
      (ite_eq_right positive).trans (Named.identifierEnd_complete named)
    have endNZ : q ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Named.identifier_bounds named).2.2.1)
    simp [nextToken, positive, Nat.not_lt.mpr bound, low, letter, finish, endNZ, word]

private theorem clear_word {text bytes : Source} {p q : Nat} (pos : 0 < p) (id : Named.IdentifierAt text p bytes q)
    {word : Source} (canon : Named.canonicalName text p q = word)
    (safe : ["and", "or", "xor", "not"].all (fun spelling : String => spelling.toList.map Char.toNat != word) = true) :
    logicalWord text p q = false := by
  apply Bool.eq_false_iff.mpr
  intro marked
  obtain ⟨spelling, inside, read⟩ := List.any_eq_true.mp marked
  have different := List.all_eq_true.mp safe spelling inside
  have extent := Named.identifier_bounds id
  have same := (Named.nameIs_iff _ _ _ _ pos (Nat.le_of_lt extent.2.2.1) extent.2.2.2).mp read
  simp [← canon, same] at different

private theorem operator_span {text : Source} {p q : Nat} {level : Level}
    (parsed : TokenAt text (skip text p) level q) : Span text p q := by
  cases parsed.terminal with
  | symbol positive within signs =>
    apply symbol_token (Nat.ne_of_gt positive) within
    omega
  | divide positive within slash _ => exact symbol_token (Nat.ne_of_gt positive) within (.inr (.inr (.inr slash)))
  | word positive id canon =>
    apply Span.usual (identifier_token (Nat.ne_of_gt positive) id _)
    rcases canon with mod | rem
    · exact clear_word positive id mod (by decide)
    · exact clear_word positive id rem (by decide)

private theorem tail_span {text : Source} {operand : Nat → ScalarExpression.Parsed → Prop} {level : Level} {left final : ScalarExpression.Parsed}
    (source : TailAt text level operand left final)
    (pieces : ∀ {p value}, operand p value → Span text p value.after) : Span text left.after final.after := by
  induction source with
  | stop => exact .empty _
  | next operator component combined rest ih =>
    have same := binary_result combined
    exact .append (operator_span operator) (.append (pieces component) (same ▸ ih))

/-- Skipping consecutive leading parentheses ends at the same cursor for any initial count. -/
theorem openings_position (text : Source) (p n m : Nat) (bound : p ≤ text.length + 1) :
    (openings text p n bound).position = (openings text p m bound).position := by
  rw [openings, openings]
  split
  · rename_i opened
    exact openings_position text _ _ _ (symbol_bounds bound opened).2
  · rfl
termination_by text.length + 1 - p
decreasing_by have extent := symbol_bounds bound (show symbol text p 40 ≠ 0 by assumption); omega

private theorem operand_rebase (file : OriginalFile) (ctx cat mask) {p q : Nat}
    (same : skip file.prefixBytes p = skip file.prefixBytes q) :
    operandKind file ctx cat mask p = operandKind file ctx cat mask q := by
  have op : symbol file.prefixBytes p 40 = symbol file.prefixBytes q 40 := by simp only [symbol, same]
  change Compose.skipAt file.prefixBytes p = Compose.skipAt file.prefixBytes q at same
  simp only [operandKind, classificationStart, op, same]

private theorem group_operand {file : OriginalFile} {ctx cat mask p q r s}
    (op : SymbolAt file.prefixBytes p 40 q) (inner : Span file.prefixBytes q r)
    (cl : SymbolAt file.prefixBytes r 41 s) (child : operandKind file ctx cat mask q = .integer) :
    operandKind file ctx cat mask p = .integer := by
  have atOpen := symbolAt_iff.mp op
  have bound : q ≤ file.prefixBytes.length + 1 := by have within := op.2.1; have endPos := op.2.2.2; omega
  have clear := scalar_group_unmarked bound inner (closing_token cl)
  have eq : classificationStart file.prefixBytes p = classificationStart file.prefixBytes q := by
    have initial : classificationStart file.prefixBytes p = some (Compose.skipAt file.prefixBytes (openings file.prefixBytes q 0 bound).position) := by
      simp [classificationStart, atOpen.1, atOpen.2, clear, bound]
    rw [initial]
    by_cases next : symbol file.prefixBytes q 40 = 0
    · simp [classificationStart, next, openings]
    · have within := (symbol_bounds bound next).2
      have unmarked : contains file.prefixBytes (symbol file.prefixBytes q 40) .booleanOperator = false := by
        apply Bool.eq_false_iff.mpr
        intro marked
        exact RelationKind.noConfusion ((marked_group next marked ctx cat mask).symm.trans child)
      simp only [classificationStart, next, unmarked, within, ↓reduceIte]
      rw [openings, dite_eq_left next]
      exact congrArg (fun run => some (Compose.skipAt file.prefixBytes run)) (openings_position file.prefixBytes _ 1 0 within)
  simpa only [operandKind, ← eq] using child

private theorem no_not {text bytes : Source} {first after : Nat} (positive : 0 < first)
    (fixed : Compose.skipAt text first = first) (named : Named.IdentifierAt text first bytes after)
    (clear : logicalWord text first after = false) : Compose.fixedAfter text first "not" true = 0 := by
  apply Classical.byContradiction
  intro present
  have extent := Named.identifier_bounds named
  obtain ⟨word, lex⟩ := Predicate.fixedIdentifier_source (text := text) (position := first) (word := "not")
    (by omega) (by decide) present
  rw [fixed] at lex
  have equal := (Named.identifier_unique lex named).2
  have spelled : Named.nameIs text first after ("not".toList.map Char.toNat) = true := by
    rw [Compose.Expressions.nameIs_fixedAfter_of_identifier text first after bytes "not" positive named, equal]
    simp
  have yes : logicalWord text first after = true := List.any_eq_true.mpr ⟨"not", by simp, spelled⟩
  rw [clear] at yes
  contradiction

private structure Classified (file : OriginalFile) (ctx : Predicate.ParseContext) (cat : Visibility.Catalog)
    (mask : PackageBindings.NameSpan) (p q : Nat) : Prop where
  span : Span file.prefixBytes p q
  kind : operandKind file ctx cat mask p = .integer
  startBytes : Cursor.byteAt file.prefixBytes (skip file.prefixBytes p) ≠ 46 ∧
    Cursor.byteAt file.prefixBytes (skip file.prefixBytes p) ≠ 62

private theorem Classified.append {file ctx cat mask p q r}
    (head : Classified file ctx cat mask p q) (tail : Span file.prefixBytes q r) : Classified file ctx cat mask p r :=
  ⟨.append head.span tail, head.kind, head.startBytes⟩

private theorem Classified.rebase {file ctx cat mask p q r} (same : skip file.prefixBytes p = skip file.prefixBytes q)
    (head : Classified file ctx cat mask q r) : Classified file ctx cat mask p r :=
  ⟨.rebase same head.span, (operand_rebase file ctx cat mask same).trans head.kind, same ▸ head.startBytes⟩

private theorem direct_number {file : OriginalFile} {p q : Nat} (ctx cat mask)
    (span : Span file.prefixBytes p q) (positive : skip file.prefixBytes p ≠ 0)
    (within : skip file.prefixBytes p ≤ file.prefixBytes.length)
    (first : let byte := Cursor.byteAt file.prefixBytes (skip file.prefixBytes p)
      (48 ≤ byte ∧ byte ≤ 57) ∨ byte = 43 ∨ byte = 45) : Classified file ctx cat mask p q := by
  dsimp only at first
  have noOpen : symbol file.prefixBytes p 40 = 0 := by
    simp [symbol, show Cursor.byteAt file.prefixBytes (skip file.prefixBytes p) ≠ 40 by omega]
  refine ⟨span, ?_, by constructor <;> omega⟩
  change Compose.skipAt file.prefixBytes p ≠ 0 at positive
  change Compose.skipAt file.prefixBytes p ≤ file.prefixBytes.length at within
  change (48 ≤ Cursor.byteAt file.prefixBytes (Compose.skipAt file.prefixBytes p) ∧
    Cursor.byteAt file.prefixBytes (Compose.skipAt file.prefixBytes p) ≤ 57) ∨
    Cursor.byteAt file.prefixBytes (Compose.skipAt file.prefixBytes p) = 43 ∨
    Cursor.byteAt file.prefixBytes (Compose.skipAt file.prefixBytes p) = 45 at first
  simp only [operandKind, classificationStart, noOpen, ↓reduceIte, positive, Nat.not_lt.mpr within, or_self, first]

private theorem identifier_operand {file : OriginalFile} {ctx cat mask p q after bytes}
    (span : Span file.prefixBytes p q) (pos : skip file.prefixBytes p ≠ 0)
    (id : Named.IdentifierAt file.prefixBytes (skip file.prefixBytes p) bytes after)
    (clear : logicalWord file.prefixBytes (skip file.prefixBytes p) after = false)
    (selected : nameKind file ctx cat mask (skip file.prefixBytes p) = .integer) : Classified file ctx cat mask p q := by
  let first := skip file.prefixBytes p
  have fixed : Compose.skipAt file.prefixBytes first = first := QualifiedNames.skip_idempotent _ _
  have notWord := no_not (Nat.pos_of_ne_zero pos) fixed id clear
  cases id with
  | identifier within letter tail =>
    have low : ∀ i, i < 65 → Cursor.byteAt file.prefixBytes first ≠ i := by
      simp only [Named.letter, decide_eq_true_eq] at letter
      dsimp only [first]; intro i hi; omega
    have noOpen : symbol file.prefixBytes p 40 = 0 := by simp [symbol, ← show first = skip file.prefixBytes p from rfl, low 40 (by decide)]
    have noNum : ¬ ((48 ≤ Cursor.byteAt file.prefixBytes first ∧ Cursor.byteAt file.prefixBytes first ≤ 57) ∨
        Cursor.byteAt file.prefixBytes first = 43 ∨ Cursor.byteAt file.prefixBytes first = 45) := by
      simp only [Named.letter, decide_eq_true_eq] at letter
      dsimp only [first]; omega
    refine ⟨span, ?_, low _ (by decide), low _ (by decide)⟩
    rw [operandKind, show classificationStart file.prefixBytes p = some first by simp [classificationStart, noOpen, first]; rfl]
    change first ≠ 0 at pos
    change first ≤ file.prefixBytes.length at within
    change Compose.fixedAfter file.prefixBytes first "not" true = 0 at notWord
    simpa only [pos, Nat.not_lt.mpr within, or_self, noNum, low 34 (by decide), low 39 (by decide), notWord,
      ne_eq, not_true_eq_false, ↓reduceIte] using selected

private theorem abs_operand {file : OriginalFile} {ctx cat mask p q v}
    (inactive : cat.role = Visibility.Role.noUserCalls)
    (word : WordAt file.prefixBytes (skip file.prefixBytes p) ("abs".toList.map Char.toNat) q)
    (child : Classified file ctx cat mask q v) : Classified file ctx cat mask p v := by
  obtain ⟨bytes, id⟩ := word.identifier
  have clear := clear_word word.positive id word.spelling (by decide)
  have pos := Nat.ne_of_gt word.positive
  have ref : QualifiedNames.At file.prefixBytes p ⟨skip file.prefixBytes p, q, 0, 0⟩ :=
    .bare word.positive id (fun dot => child.startBytes.1 dot.2.2.1)
  have named : QualifiedNames.read file.prefixBytes (skip file.prefixBytes p) = ⟨skip file.prefixBytes p, q, 0, 0⟩ :=
    (QualifiedNames.read_skipped file.prefixBytes p).trans (QualifiedNames.read_complete ref)
  have extent := Named.identifier_bounds id
  have noZero : q ≠ 0 := by omega
  have spelled := (Named.nameIs_iff _ _ _ _ word.positive (Nat.le_of_lt extent.2.2.1) extent.2.2.2).mpr word.spelling
  apply identifier_operand (.append (.usual (identifier_token pos id clear)) child.span) pos id clear
  change Named.nameIs file.prefixBytes (skip file.prefixBytes p) q [97, 98, 115] = true at spelled
  simp [nameKind, named, noZero, inactive, objectKind, spelled]

private theorem integer_starts {text : Source} {p v q : Nat} (num : ScalarLiteral.IntegerAt text p v q) :
    48 ≤ Cursor.byteAt text p ∧ Cursor.byteAt text p ≤ 57 := by
  have start {v b endPos : Nat} (m : ScalarLiteral.MantissaAt text p v b endPos) :
      48 ≤ Cursor.byteAt text p ∧ Cursor.byteAt text p ≤ 57 := by
    cases m with
    | decimal n _ | based n _ _ _ _ =>
      have digit := (ScalarLiteral.numeral_first_digit n).2
      simp only [ScalarLiteral.digitValue] at digit
      split at digit
      · assumption
      · split at digit
        · omega
        · split at digit <;> omega
  cases num with | literal mant _ _ => exact start mant

private theorem plain_atom {file : OriginalFile} {ctx cat mask p v first last}
    (names : ScalarNames file.prefixBytes ctx.scalarNames)
    (atom : AtomAt file.prefixBytes ctx.scalarNames first last false p v) : Classified file ctx cat mask p v.after := by
  cases atom with
  | unsigned nz within _ num =>
    exact direct_number ctx cat mask (numeral_span nz num) nz within (.inl (integer_starts num))
  | signed _ _ _ yes => contradiction
  | @name r i nz _ _ _ named slot live _ =>
    have flags := names named (slot ▸ live)
    cases named with
    | @bare bytes q _ id dot =>
      have fixed : skip file.prefixBytes (skip file.prefixBytes p) = skip file.prefixBytes p := QualifiedNames.skip_idempotent _ _
      change Named.IdentifierAt file.prefixBytes (skip file.prefixBytes (skip file.prefixBytes p)) bytes q at id
      rw [fixed] at id
      change 0 = 0 ∧ logicalWord file.prefixBytes (skip file.prefixBytes (skip file.prefixBytes p)) q = false at flags
      change ScalarExpression.lookup file.prefixBytes ctx.scalarNames (skip file.prefixBytes (skip file.prefixBytes p)) q 0 0 = i at slot
      rw [fixed] at flags slot
      have read : QualifiedNames.read file.prefixBytes (skip file.prefixBytes p) = ⟨skip file.prefixBytes p, q, 0, 0⟩ :=
        (QualifiedNames.read_skipped _ _).trans (QualifiedNames.read_complete (.bare (Nat.pos_of_ne_zero nz) id dot))
      have finish := Named.identifier_bounds id
      have endNZ : q ≠ 0 := by omega
      apply identifier_operand (.usual (identifier_token nz id flags.2)) nz id flags.2
      simp [nameKind, read, endNZ, slot, live]
    | qualified positive _ _ _ _ => exact False.elim (Nat.ne_of_gt positive flags.1)

private theorem integer_positive {text : Source} {p v q : Nat} (num : ScalarLiteral.IntegerAt text p v q) : p ≠ 0 := by
  have start {v b endPos : Nat} (m : ScalarLiteral.MantissaAt text p v b endPos) : p ≠ 0 := by
    cases m with
    | decimal number _ | based number _ _ _ _ => exact Nat.ne_of_gt number.1
  cases num with | literal mant _ _ => exact start mant

private theorem scalar_depth {file : OriginalFile} {ctx : Predicate.ParseContext} {cat : Visibility.Catalog} {mask}
    (names : ScalarNames file.prefixBytes ctx.scalarNames) (inactive : cat.role = .noUserCalls)
    {first last : Nat} (depth : Nat) {sign p v}
    (source : syntaxDepth file.prefixBytes ctx.scalarNames first last depth sign p v) : Classified file ctx cat mask p v.after := by
  induction depth generalizing sign p v with
  | zero => cases source
  | succ depth ih =>
    let text := file.prefixBytes
    let primary := PrimaryAt text (AtomAt text ctx.scalarNames first last false)
      (syntaxDepth text ctx.scalarNames first last depth true)
    have prim {q x} (src : primary q x) : Classified file ctx cat mask q x.after := by
      cases src with
      | atom _ atom => exact plain_atom names atom
      | grouped op inner cl =>
        have child := ih inner
        exact ⟨.group (opening_token op) child.span (closing_token cl), group_operand op child.span cl child.kind,
          by rw [op.2.2.1]; decide⟩
    have factor {q x} (src : FactorAt text primary q x) : Classified file ctx cat mask q x.after := by
      cases src with
      | primary _ src => exact prim src
      | @absolute pos value word src => exact abs_operand inactive word (prim (x := value) src)
    have term {q x} (src : TermAt text primary q x) : Classified file ctx cat mask q x.after := by
      cases src with
      | term head tail => exact (factor head).append (tail_span tail (fun part => (factor part).span))
    change Precedence.ExpressionAt text primary sign p v at source
    cases source with
    | expression head tail =>
      apply Classified.append (tail := tail_span tail (fun part => (term part).span))
      cases head with
      | ordinary _ _ _ src => exact (term src).rebase (QualifiedNames.skip_idempotent text _).symm
      | minimum nz within minus num _ =>
        apply direct_number _ _ _ _ nz within (.inr (.inr minus))
        exact .append (symbol_token nz within (.inr (.inl minus))) (numeral_span (integer_positive num) num)
      | signed nz within sign _ src =>
        have body := ((term src).rebase (QualifiedNames.skip_idempotent text _).symm).span
        apply direct_number _ _ _ _ nz within (.inr sign)
        exact .append (symbol_token nz within (sign.elim Or.inl (fun minus => Or.inr (Or.inl minus)))) body

/-- Arithmetic routing on the complete syntax of a successful static scalar.
Parenthesized arithmetic includes every nested scalar operation and every
native literal spelling, including based digits and optional exponents. -/
theorem scalar_operand {file : OriginalFile} {ctx : Predicate.ParseContext} {cat : Visibility.Catalog}
    (inactive : cat.role = .noUserCalls) (mask : PackageBindings.NameSpan)
    (names : ScalarNames file.prefixBytes ctx.scalarNames) {p value result}
    (read : ScalarExpression.At file.prefixBytes ctx.scalarNames p value result (elaborating := true)) :
    operandKind file ctx cat mask p = .integer := by
  obtain ⟨depth, parsed⟩ := read.grammar
  exact (scalar_depth (mask := mask) names inactive depth parsed).kind

/-- The complete balanced scalar span carries a following comparison back to
the start of the group scanner, across every internal pair of parentheses. -/
theorem scalar_before_mark {file : OriginalFile} {ctx : Predicate.ParseContext} {cat : Visibility.Catalog}
    (inactive : cat.role = .noUserCalls) (mask : PackageBindings.NameSpan)
    (names : ScalarNames file.prefixBytes ctx.scalarNames) {p value result}
    (bounded : p ≤ file.prefixBytes.length + 1)
    (read : ScalarExpression.At file.prefixBytes ctx.scalarNames p value result (elaborating := true))
    (following : ∀ st : CursorState, st.position = result.after → st.nested = 0 →
      Reading file.prefixBytes .booleanOperator st true) : contains file.prefixBytes p .booleanOperator = true := by
  obtain ⟨depth, parsed⟩ := read.grammar
  rw [contains, dite_eq_left bounded]
  apply (run_iff bounded true).mpr
  apply (scalar_depth (mask := mask) names inactive depth parsed).span.reading _ rfl
  intro st pos height
  exact following st pos (by dsimp at height; omega)

/-- A successful scalar operand after the equality sign cannot supply the
second byte of an association arrow to the group scanner. -/
theorem scalar_after_equal {file : OriginalFile} {ctx : Predicate.ParseContext} {cat : Visibility.Catalog}
    (inactive : cat.role = .noUserCalls) (mask : PackageBindings.NameSpan)
    (names : ScalarNames file.prefixBytes ctx.scalarNames) {p value result}
    (bounded : p ≤ file.prefixBytes.length + 1)
    (read : ScalarExpression.At file.prefixBytes ctx.scalarNames p value result (elaborating := true)) :
    Cursor.byteAt file.prefixBytes p ≠ 62 := by
  intro arrow
  have extent := ScalarExpression.sourceSyntax_bounds bounded read.grammar
  have fixed : skip file.prefixBytes p = p := by
    rw [skip, ite_eq_right (Nat.ne_of_gt extent.1), Cursor.triviaPosition_equation _ _ extent.1 bounded]
    have inside : p ≤ file.prefixBytes.length := by omega
    simp [Nat.not_lt.mpr inside, arrow, whitespace]
  obtain ⟨depth, parsed⟩ := read.grammar
  exact (scalar_depth (mask := mask) names inactive depth parsed).startBytes.2 (by simpa only [fixed] using arrow)

/-- On a package-global frame the leading length test is absent. The selected
relation grammar therefore reads the same scalar head at its original cursor. -/
theorem scalar_relation {file : OriginalFile} {ctx : Predicate.ParseContext} {cat : Visibility.Catalog}
    (inactive : cat.role = .noUserCalls) (mask : PackageBindings.NameSpan)
    (names : ScalarNames file.prefixBytes ctx.scalarNames) (empty : ctx.names = []) {p value result}
    (read : ScalarExpression.At file.prefixBytes ctx.scalarNames p value result (elaborating := true)) :
    relationKind file ctx cat mask p = .integer := by
  have noLength : (Predicate.lengthAt file.prefixBytes ctx p false).after = 0 := by
    simp [Predicate.lengthAt, empty, Compose.lookupName, Compose.lookupFrom, Compose.lookupList]
  simpa only [relationKind, noLength, ne_eq, not_true_eq_false, ↓reduceIte] using scalar_operand inactive mask names read

end Silver.ScalarFunctions.Initializers.PackageNoCalls.Classifier
