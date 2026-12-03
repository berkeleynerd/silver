module

public import Silver.ScalarWorkerPackageGlobalClassifier
public import Silver.StaticBooleanReaderDefinitions

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls.Classifier
open Compose Predicate ScalarExpression.Precedence Occurrence Occurrence.Mixed GroupScan
open BooleanElaboration.Native

/-- Package-global tables at the actual condition cursor. A hit on a known
Boolean declaration cannot also resolve as a scalar or use the declaring mask.
The literal arm checks visibility in the original static reader itself. -/
structure BooleanFrame (text : Source) (frame : ParserState) (ctx : ParseContext) : Prop where
  scalars : ctx.scalarNames = frame.scalarNames
  flags : ctx.booleanNames = frame.booleanNames
  strings : ctx.names = []
  arrays : ctx.arrayNames = []
  types : ctx.arrayTypes = []
  scalarRows : ScalarNames text ctx.scalarNames
  booleanRows : ∀ {p ref}, QualifiedNames.At text p ref →
    BooleanBindings.lookup text frame.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter ≠ 0 →
    ScalarExpression.lookup text ctx.scalarNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter = 0 ∧
    (ref.qualifierFirst = 0 → Named.nameIs text ref.first ref.after [97, 98, 115] = false ∧
      ¬ (ctx.maskFirst ≠ 0 ∧ Named.equalName text ctx.maskFirst ctx.maskAfter ref.first ref.after = true))

private def addLeading (st : CursorState) : CursorState := {st with leading := st.leading + 1}

private theorem advance_leading {st next : CursorState} {q token}
    (step : advance st .booleanOperator q token = .next next) :
    advance (addLeading st) .booleanOperator q token = .next (addLeading next) := by
  cases st with
  | mk p l n a =>
    cases l <;> cases n <;> cases a <;> cases token <;> simp_all [advance, addLeading] <;> subst next <;> simp

private theorem matched_leading {st : CursorState} {q token}
    (step : advance st .booleanOperator q token = .finished true) :
    advance (addLeading st) .booleanOperator q token = .finished true := by
  cases st with
  | mk p l n a =>
    cases l <;> cases n <;> cases a <;> cases token <;> simp_all [advance, addLeading]

private theorem reading_leading {text : Source} {st : CursorState} {b : Bool}
    (read : Reading text .booleanOperator st b) (hit : b = true) : Reading text .booleanOperator (addLeading st) true := by
  induction read with
  | endOfSource => contradiction
  | matched token step => exact .matched token (matched_leading (hit ▸ step))
  | skipped token step tail ih => exact .skipped token (advance_leading step) (ih hit)

private theorem marked_opening {text : Source} {p q}
    (bound : p ≤ text.length + 1) (op : ScalarExpression.SymbolAt text p 40 q)
    (hit : contains text q .booleanOperator = true) : contains text p .booleanOperator = true := by
  have limit : q ≤ text.length + 1 := by have := op.2.1; have := op.2.2.2; omega
  rw [contains, dite_eq_left limit] at hit
  rw [contains, dite_eq_left bound]
  apply (run_iff bound true).mpr
  have child := reading_leading ((run_iff limit true).mp hit) rfl
  change Compose.skipAt text p ≠ 0 ∧ Compose.skipAt text p ≤ text.length ∧
    Cursor.byteAt text (Compose.skipAt text p) = 40 ∧ q = Compose.skipAt text p + 1 at op
  have token : nextToken text p = some (q, .opening) := by
    simp [nextToken, op.1, Nat.not_lt.mpr op.2.1, op.2.2.1, op.2.2.2]
  exact .skipped token rfl child

/-- A leading group either selects Boolean through a visible mark or starts
its operand classification at exactly the same byte as its inner expression. -/
theorem group_routing {file : OriginalFile} {ctx cat mask p q}
    (op : ScalarExpression.SymbolAt file.prefixBytes p 40 q) :
    operandKind file ctx cat mask p = .boolean ∨
      classificationStart file.prefixBytes p = classificationStart file.prefixBytes q := by
  have tok := ScalarExpression.symbolAt_iff.mp op
  have lim : q ≤ file.prefixBytes.length + 1 := by have := op.2.1; have := op.2.2.2; omega
  by_cases outer : contains file.prefixBytes q .booleanOperator = true
  · exact .inl (marked_group (tok.1 ▸ tok.2) (tok.1 ▸ outer) ctx cat mask)
  · have clear := Bool.eq_false_iff.mpr outer
    right
    have first : classificationStart file.prefixBytes p =
        some (Compose.skipAt file.prefixBytes (openings file.prefixBytes q 0 lim).position) := by
      simp [classificationStart, tok.1, tok.2, clear, lim]
    rw [first]
    by_cases next : ScalarExpression.symbol file.prefixBytes q 40 = 0
    · simp [classificationStart, next, openings]
    · have extent := (ScalarExpression.symbol_bounds lim next).2
      have child := (ScalarExpression.symbolAt_iff).mpr ⟨rfl, next⟩
      have unmarked : contains file.prefixBytes (ScalarExpression.symbol file.prefixBytes q 40) .booleanOperator = false :=
        Bool.eq_false_iff.mpr (fun seen => outer (marked_opening lim child seen))
      simp only [classificationStart, next, unmarked, extent, ↓reduceIte]
      rw [openings, dite_eq_left next]
      exact congrArg (fun endPos => some (Compose.skipAt file.prefixBytes endPos)) (openings_position _ _ 1 0 extent)

private theorem boolean_group {file : OriginalFile} {ctx cat mask p q}
    (op : ScalarExpression.SymbolAt file.prefixBytes p 40 q)
    (inner : operandKind file ctx cat mask q = .boolean ∨ contains file.prefixBytes q .booleanOperator = true) :
    operandKind file ctx cat mask p = .boolean := by
  rcases group_routing (ctx := ctx) (cat := cat) (mask := mask) op with marked | equal
  · exact marked
  · rcases inner with kind | hit
    · simpa only [operandKind, ← equal] using kind
    · have tok := ScalarExpression.symbolAt_iff.mp op
      exact marked_group (tok.1 ▸ tok.2) (tok.1 ▸ hit) ctx cat mask

private theorem fixed_comparison {text : Source} {p} (present : (Predicate.comparisonAt text p).after ≠ 0) :
    ∃ w ∈ ["/=", "<=", ">=", "=", "<", ">"], fixedAfter text p w false ≠ 0 ∧
      fixedAfter text p w false = (Predicate.comparisonAt text p).after := by
  generalize eq : Predicate.comparisonAt text p = reading at *
  unfold Predicate.comparisonAt at eq
  split at eq
  · exact ⟨"/=", by decide, by assumption, congrArg Predicate.ComparisonResult.after eq⟩
  · split at eq
    · exact ⟨"<=", by decide, by assumption, congrArg Predicate.ComparisonResult.after eq⟩
    · split at eq
      · exact ⟨">=", by decide, by assumption, congrArg Predicate.ComparisonResult.after eq⟩
      · split at eq
        · exact ⟨"=", by decide, by assumption, congrArg Predicate.ComparisonResult.after eq⟩
        · split at eq
          · exact ⟨"<", by decide, by assumption, congrArg Predicate.ComparisonResult.after eq⟩
          · split at eq
            · exact ⟨">", by decide, by assumption, congrArg Predicate.ComparisonResult.after eq⟩
            · exact False.elim (present (congrArg Predicate.ComparisonResult.after eq.symm))

private theorem punctuation_byte {text : Source} {p : Nat} {w : String} {i byte : Nat}
    (bound : p ≤ text.length + 1) (present : fixedAfter text p w false ≠ 0)
    (atIndex : (w.toList.map Char.toNat)[i]? = some byte) (ordinary : Named.letter byte = false) :
    Cursor.byteAt text (skipAt text p + i) = byte := by
  obtain ⟨fit, value⟩ := List.getElem?_eq_some_iff.mp atIndex
  have matched := (fixedAfter_fields bound present).2.2.1
  simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at matched
  exact lowercase_symbol ordinary ((matched.1.2 ⟨i, fit⟩).trans value)

private theorem read_mark_token {text : Source} {p : Nat} {st : CursorState}
    (here : st.position = p) (level : st.nested = 0)
    (pos : skipAt text p ≠ 0) (bound : skipAt text p ≤ text.length)
    (mark : Cursor.byteAt text (skipAt text p) = 60 ∨ Cursor.byteAt text (skipAt text p) = 62 ∨
      (Cursor.byteAt text (skipAt text p) = 61 ∧ Cursor.byteAt text (skipAt text p + 1) ≠ 62)) :
    Reading text .booleanOperator st true := by
  have token : nextToken text p = some (skipAt text p + 1, .booleanOperator) := by
    rcases mark with lt | gt | ⟨eq, endByte⟩ <;> simp [nextToken, Nat.not_lt.mpr bound, *]
  exact .matched (here ▸ token) (by simp [advance, level])

private theorem comparison_reading {text : Source} {p : Nat} {st : CursorState}
    (bound : p ≤ text.length + 1) (present : (Predicate.comparisonAt text p).after ≠ 0)
    (noArrow : Cursor.byteAt text (Predicate.comparisonAt text p).after ≠ 62) (here : st.position = p)
    (level : st.nested = 0) : Reading text .booleanOperator st true := by
  obtain ⟨w, words, token, finish⟩ := fixed_comparison present
  have fields := fixedAfter_fields bound token
  have ordered {c : Nat} (first : (w.toList.map Char.toNat)[0]? = some c) (kind : c = 60 ∨ c = 62)
      (size : 0 < w.toList.length) : Reading text .booleanOperator st true := by
    have raw := punctuation_byte bound token first (by rcases kind with rfl | rfl <;> decide)
    simp only [Nat.add_zero] at raw
    exact read_mark_token here level fields.1 (by have := fields.2.1; omega)
      (kind.elim (fun x => .inl (raw.trans x)) (fun x => .inr (.inl (raw.trans x))))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at words
  rcases words with rfl | rfl | rfl | rfl | rfl | rfl
  · have slash := punctuation_byte bound token (i := 0) (byte := 47) (by decide) (by decide)
    have eq := punctuation_byte bound token (i := 1) (byte := 61) (by decide) (by decide)
    simp only [Nat.add_zero] at slash
    have len : "/=".toList.length = 2 := by decide
    have inside : skipAt text p + 1 ≤ text.length := by have := fields.2.1; omega
    have ineq : skipAt text p ≤ text.length := by omega
    have first : nextToken text p = some (skipAt text p + 1, .ordinary) := by
      simp [nextToken, fields.1, Nat.not_lt.mpr ineq, slash, Named.letter]
    have fixed : skipAt text (skipAt text p + 1) = skipAt text p + 1 := by
      rw [skipAt, ite_eq_right (by omega), Cursor.triviaPosition_equation _ _ (by omega) (by omega)]
      simp [Nat.not_lt.mpr inside, eq, whitespace]
    rw [← here] at first
    refine .skipped first (by simp only [advance, here]) (read_mark_token (st := {st with position := skipAt text p + 1, atStart := false})
      rfl level (by rw [fixed]; omega) (by rwa [fixed]) (.inr (.inr ⟨by rwa [fixed], ?_⟩)))
    rw [fixed]
    rw [← finish, fields.2.2.2, len] at noArrow
    exact noArrow
  · exact ordered (c := 60) (by decide) (.inl rfl) (by decide)
  · exact ordered (c := 62) (by decide) (.inr rfl) (by decide)
  · have eq := punctuation_byte bound token (i := 0) (byte := 61) (by decide) (by decide)
    have len : "=".toList.length = 1 := by decide
    simp only [Nat.add_zero] at eq
    apply read_mark_token here level fields.1 (by have := fields.2.1; omega) (.inr (.inr ⟨eq, ?_⟩))
    rw [← finish, fields.2.2.2, len] at noArrow
    exact noArrow
  · exact ordered (c := 60) (by decide) (.inl rfl) (by decide)
  · exact ordered (c := 62) (by decide) (.inr rfl) (by decide)

private theorem scalar_comparison {file : OriginalFile} {ctx : ParseContext} {cat : Visibility.Catalog} {mask : PackageBindings.NameSpan} {frame p}
    (domain : BooleanFrame file.prefixBytes frame ctx) (inactive : cat.role = .noUserCalls)
    (bound : p ≤ file.prefixBytes.length + 1)
    (left : (ScalarExpression.read file.prefixBytes p frame.scalarNames (elaborating := true)).after ≠ 0)
    (op : (Predicate.comparisonAt file.prefixBytes (ScalarExpression.read file.prefixBytes p frame.scalarNames
      (elaborating := true)).after).after ≠ 0)
    (right : (ScalarExpression.read file.prefixBytes (Predicate.comparisonAt file.prefixBytes
      (ScalarExpression.read file.prefixBytes p frame.scalarNames (elaborating := true)).after).after
      frame.scalarNames (elaborating := true)).after ≠ 0) : contains file.prefixBytes p .booleanOperator = true := by
  rw [← domain.scalars] at left op right
  obtain ⟨a, lhs⟩ := ScalarExpression.read_sound bound left
  have middle := (ScalarExpression.sourceSyntax_bounds bound lhs.grammar).2.2
  have next := comparison_bound _ _ middle
  obtain ⟨b, rhs⟩ := ScalarExpression.read_sound next right
  exact scalar_before_mark inactive mask domain.scalarRows bound lhs
    (fun _ cursor level => comparison_reading middle op (scalar_after_equal inactive mask domain.scalarRows next rhs) cursor level)

private def staticContext (frame : ParserState) : ParseContext := (BooleanDeclarationNative.contextOf ⟨frame, false, false⟩).model

private inductive PrimaryOrigin (text : Source) (frame : ParserState) (p : Nat) : Prop
  | grouped : fixedAfter text p "(" false ≠ 0 →
      (closedReader .condition text frame (fixedAfter text p "(" false)).after ≠ 0 → PrimaryOrigin text frame p
  | name (ref : QualifiedNames.Reference) : QualifiedNames.At text p ref →
      BooleanBindings.lookup text frame.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter ≠ 0 →
      PrimaryOrigin text frame p
  | literal (ref : QualifiedNames.Reference) : QualifiedNames.At text p ref → ref.qualifierFirst = 0 →
      booleanAtomAfter text (staticContext frame) p ≠ 0 →
      (Named.nameIs text ref.first ref.after [116, 114, 117, 101] = true ∨
        Named.nameIs text ref.first ref.after [102, 97, 108, 115, 101] = true) → PrimaryOrigin text frame p

private theorem primary_origin {text : Source} {frame p} (bound : p ≤ text.length + 1)
    (present : (closedReader .primary text frame p).after ≠ 0) : PrimaryOrigin text frame p := by
  rw [closed_stage_equation _ _ _ _ bound] at present
  change (primaryStep modelImports (closedReader .condition) text frame p).after ≠ 0 at present
  dsimp only [primaryStep, modelImports] at present
  split at present
  · exact False.elim (present rfl)
  · split at present
    · rename_i op
      exact .grouped op (Compose.Expressions.model_fixed_input_nonzero text _ ")" false present)
    · split at present
      · rename_i name
        exact .name _ (QualifiedNames.read_sound _ _ present) name.1
      · split at present
        · rename_i allowed
          split at present
          · rename_i spelled
            exact .literal _ (QualifiedNames.read_sound _ _ present) allowed.2.1 allowed.2.2.2.2 (.inl spelled)
          · split at present
            · rename_i spelled
              exact .literal _ (QualifiedNames.read_sound _ _ present) allowed.2.1 allowed.2.2.2.2 (.inr spelled)
            · exact False.elim (present rfl)
        · exact False.elim (present rfl)

private theorem named_operand {file : OriginalFile} {ctx cat mask p ref} (refAt : QualifiedNames.At file.prefixBytes p ref)
    (kind : nameKind file ctx cat mask (skipAt file.prefixBytes p) = .boolean) : operandKind file ctx cat mask p = .boolean := by
  have lead : 0 < skipAt file.prefixBytes p ∧ skipAt file.prefixBytes p ≤ file.prefixBytes.length ∧
      Named.letter (Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p)) = true := by
    cases refAt with
    | bare positive id _ | qualified positive id _ _ _ => cases id with | identifier within letter _ => exact ⟨positive, within, letter⟩
  have low : ∀ i, i < 65 → Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) ≠ i := by
    simp only [Named.letter, decide_eq_true_eq] at lead
    intro i hi; omega
  have noOpen : ScalarExpression.symbol file.prefixBytes p 40 = 0 := by
    simp [ScalarExpression.symbol, show ScalarExpression.skip file.prefixBytes p = skipAt file.prefixBytes p from rfl, low 40 (by decide)]
  have notNum : ¬ ((48 ≤ Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) ∧
      Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) ≤ 57) ∨
      Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) = 43 ∨ Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) = 45) := by
    simp only [Named.letter, decide_eq_true_eq] at lead
    omega
  simp [operandKind, classificationStart, noOpen, Nat.ne_of_gt lead.1, Nat.not_lt.mpr lead.2.1, notNum,
    low 34 (by decide), low 39 (by decide), kind]

private theorem widened_lookup (text : Source) (names : ScalarExpression.Environment) (first after : Nat) :
    ScalarExpression.lookup text (ScalarExpression.bodyEnvironment names) first after =
      ScalarExpression.lookup text names first after := by
  have loop (count : Nat) :
      ScalarExpression.lookupFrom text (ScalarExpression.bodyEnvironment names) first after count =
        ScalarExpression.lookupFrom text names first after count := by
    induction count with
    | zero => rfl
    | succ count ih =>
      simp only [ScalarExpression.lookupFrom, ScalarExpression.bodyEnvironment_binding,
        ScalarExpression.bodyBinding_first, ScalarExpression.bodyBinding_after,
        ScalarExpression.bodyBinding_qualifierFirst, ScalarExpression.bodyBinding_qualifierAfter, ih]
  simpa only [ScalarExpression.lookup, ScalarExpression.bodyEnvironment_length] using loop names.length

private theorem literal_unshadowed {text : Source} {frame p ref} (src : QualifiedNames.At text p ref)
    (bare : ref.qualifierFirst = 0) (guarded : booleanAtomAfter text (staticContext frame) p ≠ 0) :
    ScalarExpression.lookup text frame.scalarNames ref.first ref.after = 0 := by
  by_cases zero : ScalarExpression.lookup text frame.scalarNames ref.first ref.after = 0
  · exact zero
  · have hit : ScalarExpression.lookup text (staticContext frame).scalarNames ref.first ref.after ≠ 0 := by
      change ScalarExpression.lookup text (ScalarExpression.bodyEnvironment frame.scalarNames) ref.first ref.after ≠ 0
      rwa [widened_lookup]
    simp [booleanAtomAfter, ScalarExpression.readReference, QualifiedNames.read_complete src, bare, hit] at guarded

private theorem actual_name {file : OriginalFile} {ctx cat mask frame p ref}
    (dom : BooleanFrame file.prefixBytes frame ctx) (inactive : cat.role = Visibility.Role.noUserCalls)
    (src : QualifiedNames.At file.prefixBytes p ref)
    (hit : BooleanBindings.lookup file.prefixBytes frame.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter ≠ 0) :
    operandKind file ctx cat mask p = .boolean := by
  obtain ⟨scalar, bareRows⟩ := dom.booleanRows src hit
  have endPos : ref.after ≠ 0 := by cases src with
    | bare _ id _ | qualified _ _ _ _ id => have := (Named.identifier_bounds id).2.2.1; dsimp; omega
  have read : QualifiedNames.read file.prefixBytes (skipAt file.prefixBytes p) = ref :=
    (QualifiedNames.read_skipped file.prefixBytes p).trans (QualifiedNames.read_complete src)
  apply named_operand src
  simp only [nameKind, read, endPos, scalar, inactive, ne_eq, not_true_eq_false, ↓reduceIte]
  by_cases bare : ref.qualifierFirst = 0
  · have tail := (reference_unqualified src bare).2
    obtain ⟨noAbs, noMask⟩ := bareRows bare
    have present : ref.first ≠ 0 ∧ ref.first < ref.after := by
      cases src with
      | bare pos id _ => exact ⟨Nat.ne_of_gt pos, (Named.identifier_bounds id).2.2.1⟩
      | qualified _ _ _ pos id => exact ⟨Nat.ne_of_gt pos, (Named.identifier_bounds id).2.2.1⟩
    rw [bare, tail] at scalar hit
    have bo : booleanAtomAfter file.prefixBytes ctx (skipAt file.prefixBytes p) = ref.after := by
      simp [booleanAtomAfter, ScalarExpression.readReference, read, present.1, Nat.not_le_of_gt present.2,
        bare, noMask, scalar, dom.strings, dom.arrays, dom.types, dom.flags, hit, lookupName, lookupFrom, lookupList,
        ArrayBindings.lookup, ArrayBindings.lookupFrom, ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]
    simp [objectKind, bare, noAbs, dom.arrays, dom.types, dom.strings, bo, endPos,
      lookupName, lookupFrom, lookupList, ArrayBindings.lookup, ArrayBindings.lookupFrom,
      ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]
  · simp [objectKind, bare]

private theorem actual_literal {file : OriginalFile} {ctx cat mask frame p ref}
    (dom : BooleanFrame file.prefixBytes frame ctx) (inactive : cat.role = Visibility.Role.noUserCalls)
    (src : QualifiedNames.At file.prefixBytes p ref) (bare : ref.qualifierFirst = 0)
    (visible : booleanAtomAfter file.prefixBytes (staticContext frame) p ≠ 0)
    (spelled : Named.nameIs file.prefixBytes ref.first ref.after [116, 114, 117, 101] = true ∨
      Named.nameIs file.prefixBytes ref.first ref.after [102, 97, 108, 115, 101] = true) : operandKind file ctx cat mask p = .boolean := by
  have scalar := literal_unshadowed src bare visible
  have noOther {bytes : Source} (other : bytes.length ≠ 4 ∧ bytes.length ≠ 5) :
      Named.nameIs file.prefixBytes ref.first ref.after bytes = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq, List.length_cons, List.length_nil] at spelled same
    rcases spelled with tr | fl <;> omega
  have abs := noOther (bytes := [97, 98, 115]) (by decide)
  have int := noOther (bytes := [105, 110, 116, 101, 103, 101, 114]) (by decide)
  have read : QualifiedNames.read file.prefixBytes (skipAt file.prefixBytes p) = ref :=
    (QualifiedNames.read_skipped file.prefixBytes p).trans (QualifiedNames.read_complete src)
  have tail := (reference_unqualified src bare).2
  apply named_operand src
  simp [nameKind, read, bare, tail, dom.scalars, scalar, inactive, objectKind, abs, int, dom.arrays, dom.types,
    dom.strings, lookupName, lookupFrom, lookupList, ArrayBindings.lookup, ArrayBindings.lookupFrom,
    ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]

theorem not_operand {file : OriginalFile} {p : Nat} (ctx cat mask) (bound : p ≤ file.prefixBytes.length + 1)
    (word : fixedAfter file.prefixBytes p "not" true ≠ 0) : operandKind file ctx cat mask p = .boolean := by
  have fields := fixedAfter_fields bound word
  have matched := fields.2.2.1
  simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at matched
  have initial := matched.1.2 ⟨0, by decide⟩
  change lowercase (Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p + 0)) = 110 at initial
  rw [Nat.add_zero] at initial
  have letter : 65 ≤ Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) := by
    unfold lowercase at initial; split at initial <;> omega
  have inside : skipAt file.prefixBytes p ≤ file.prefixBytes.length := by
    have extent := fields.2.1
    change skipAt file.prefixBytes p + 3 ≤ file.prefixBytes.length + 1 at extent
    omega
  have low : ∀ i, i < 65 → Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) ≠ i := by intro i hi; omega
  have notNum : ¬ ((48 ≤ Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) ∧
      Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) ≤ 57) ∨
      Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) = 43 ∨ Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) = 45) := by omega
  have noOpen : ScalarExpression.symbol file.prefixBytes p 40 = 0 := by
    simp [ScalarExpression.symbol, show ScalarExpression.skip file.prefixBytes p = skipAt file.prefixBytes p from rfl, low 40 (by decide)]
  simp [operandKind, classificationStart, noOpen, fields.1, Nat.not_lt.mpr inside, notNum, low 34 (by decide),
    low 39 (by decide), fixedAfter_skipped bound, word]

private def HeadResult (file : OriginalFile) (ctx : ParseContext) (cat : Visibility.Catalog) (mask : PackageBindings.NameSpan)
    (stage : ReaderStage) (p : Nat) : Prop := match stage with
  | .primary | .factor => operandKind file ctx cat mask p = .boolean
  | .relation | .condition => operandKind file ctx cat mask p = .boolean ∨ contains file.prefixBytes p .booleanOperator = true

private theorem classify_stage {file : OriginalFile} {ctx frame cat}
    (dom : BooleanFrame file.prefixBytes frame ctx) (inactive : cat.role = Visibility.Role.noUserCalls)
    (mask : PackageBindings.NameSpan) (stage : ReaderStage) (p : Nat) (bound : p ≤ file.prefixBytes.length + 1)
    (present : (closedReader stage file.prefixBytes frame p).after ≠ 0) : HeadResult file ctx cat mask stage p := by
  let text := file.prefixBytes
  match stage with
  | .primary =>
    cases primary_origin bound present with
    | grouped op nested =>
      have token : ScalarExpression.SymbolAt file.prefixBytes p 40 (fixedAfter file.prefixBytes p "(" false) :=
        fixedSymbol_source (byte := '(') bound (by unfold OrdinarySymbol; decide) op
      exact boolean_group token (classify_stage dom inactive mask .condition _
        (fixedAfter_result_bound _ _ "(" false (by decide)) nested)
    | name _ atName hit => exact actual_name dom inactive atName hit
    | literal _ atName bare visible spelled => exact actual_literal dom inactive atName bare visible spelled
  | .factor =>
    by_cases negated : fixedAfter text p "not" true ≠ 0
    · exact not_operand ctx cat mask bound negated
    · have none := Classical.not_not.mp negated
      rw [closed_stage_equation _ _ _ _ bound] at present
      change (factorStep modelImports (closedReader .primary) text frame p).after ≠ 0 at present
      simp only [factorStep, modelImports, none, ne_eq, not_true_eq_false, ↓reduceIte] at present
      exact classify_stage dom inactive mask .primary p bound present
  | .relation =>
    rw [closed_stage_equation _ _ _ _ bound] at present
    change (relationStep modelImports (closedReader .factor) text frame p).after ≠ 0 at present
    dsimp only [relationStep, modelImports] at present
    split at present
    · rename_i selected
      split at present
      · exact False.elim (present rfl)
      · exact Or.inr (scalar_comparison (mask := mask) dom inactive bound selected.1 selected.2 present)
    · split at present
      · exact False.elim (present rfl)
      · rename_i left
        exact Or.inl (classify_stage dom inactive mask .factor p bound left)
  | .condition =>
    rw [closed_stage_equation _ _ _ _ bound] at present
    change (runCondition (closedReader .relation) text frame p).after ≠ 0 at present
    dsimp only [runCondition] at present
    split at present
    · exact False.elim (present rfl)
    · rename_i first
      exact classify_stage dom inactive mask .relation p bound first
termination_by stage.measure file.prefixBytes p
decreasing_by
  all_goals first
    | exact stage_lower (by decide) (Nat.le_refl _)
    | exact stage_forward _ _ (Compose.Expressions.model_fixed_advances _ _ "(" false (by assumption)
        (by decide) (by assumption)) (fixedAfter_result_bound _ _ "(" false (by decide))

/-- Every factor actually accepted by the original static reader selects
the Boolean operand grammar in the call-aware reader. The original lookup,
literal visibility, group, and scalar comparison guards all participate. -/
theorem boolean_operand {file : OriginalFile} {ctx frame cat}
    (dom : BooleanFrame file.prefixBytes frame ctx) (inactive : cat.role = Visibility.Role.noUserCalls)
    (mask : PackageBindings.NameSpan) {p} (bound : p ≤ file.prefixBytes.length + 1)
    (present : (closedReader .factor file.prefixBytes frame p).after ≠ 0) :
    operandKind file ctx cat mask p = .boolean := classify_stage dom inactive mask .factor p bound present

theorem boolean_relation {file : OriginalFile} {ctx frame cat}
    (dom : BooleanFrame file.prefixBytes frame ctx) (inactive : cat.role = Visibility.Role.noUserCalls)
    (mask : PackageBindings.NameSpan) {p} (bound : p ≤ file.prefixBytes.length + 1)
    (present : (closedReader .factor file.prefixBytes frame p).after ≠ 0) :
    relationKind file ctx cat mask p = .boolean := by
  have length : (lengthAt file.prefixBytes ctx p false).after = 0 := by
    simp [lengthAt, dom.strings, lookupName, lookupFrom, lookupList]
  simpa only [relationKind, length, ne_eq, not_true_eq_false, ↓reduceIte] using boolean_operand dom inactive mask bound present

end Silver.ScalarFunctions.Initializers.PackageNoCalls.Classifier
