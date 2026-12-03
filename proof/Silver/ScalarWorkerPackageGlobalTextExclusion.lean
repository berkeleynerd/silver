module

public import Silver.ScalarWorkerPackageGlobalBooleanClassifier
public import Silver.ScalarInitializerPackageNoCallsAtom
public import Silver.PredicateCharacterReadings
public import Silver.ProcedureNameQualified

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackageNoCalls.Classifier
open Compose Predicate Occurrence Occurrence.Mixed BooleanElaboration.Native

private abbrev routedHead (file : OriginalFile) (ctx : ParseContext) (p : Nat) :=
  operandKind file ctx noFunctions ⟨0, 0⟩ p

private theorem absent_binding {name : Bindings.BindingInfo} {i : Nat} :
    (Bindings.BindingEnvironment.get [] i) ≠ some name := by simp [Bindings.BindingEnvironment.get]

private theorem character_literal_only {text names scalars arrays initials elaborating p e v}
    (source : CharacterAt text names scalars arrays initials elaborating p e v)
    (empty : names = []) : v.nonliteralSeen = false := by
  induction source with
  | literal => rfl
  | reference _ _ _ _ member _ _ => exact False.elim (absent_binding (empty ▸ member))
  | indexed _ _ _ indexed => exact False.elim (absent_binding (empty ▸ indexed.selected))
  | parenthesized _ _ _ _ ih => exact ih

/-- No Character relation can meet the actual nonliteral-operand guard in an
empty String/Character environment, at any cursor or flow. -/
theorem character_excluded {text : Source} {ctx : ParseContext} (empty : ctx.names = [])
    (p : Nat) (flow : ActiveFlow) (initials : ArrayBindings.Initials := []) :
    (characterCondition text ctx p flow initials).after = 0 := by
  apply Classical.byContradiction
  intro hit
  obtain ⟨_, relation⟩ := characterRelation_sound hit
  generalize out : characterCondition text ctx p flow initials = result at relation
  cases relation with
  | comparison lhs rhs _ _ _ either => simp [character_literal_only lhs empty, character_literal_only rhs empty] at either

private theorem visible_integer_unbound {text : Source} {ctx : ParseContext} {first after}
    (visible : ctx.integerHidden text = false)
    (spelled : Named.nameIs text first after ("integer".toList.map Char.toNat) = true) :
    BooleanBindings.lookup text ctx.booleanNames first after = 0 := by
  apply Classical.byContradiction
  intro hit
  let index := BooleanBindings.lookup text ctx.booleanNames first after
  change index ≠ 0 at hit
  have bound : index ≤ ctx.booleanNames.length := BooleanBindings.lookup_bound text ctx.booleanNames first after
  have member : BooleanBindings.binding ctx.booleanNames index ∈ ctx.booleanNames := by
    simp only [BooleanBindings.binding, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : index - 1 < ctx.booleanNames.length),
      Option.getD_some]
    exact List.getElem_mem ..
  have word := nameIs_of_equalName (booleanLookupFrom_spelling (count := ctx.booleanNames.length) rfl hit) spelled
  have bare := booleanLookupFrom_qualifier (count := ctx.booleanNames.length) (qualifierFirst := 0)
    (qualifierAfter := 0) rfl hit
  simp only [QualifiedNames.qualifierMatches, ite_true, beq_iff_eq] at bare
  have hidden : BooleanBindings.hidesInteger text ctx.booleanNames = true :=
    List.any_eq_true.mpr ⟨_, member, Bool.and_eq_true_iff.mpr ⟨decide_eq_true bare, word⟩⟩
  simp [ParseContext.integerHidden, hidden] at visible

private theorem quote_kind {file : OriginalFile} {ctx : ParseContext} {p}
    (positive : skipAt file.prefixBytes p ≠ 0) (bound : skipAt file.prefixBytes p ≤ file.prefixBytes.length)
    (quote : Cursor.byteAt file.prefixBytes (skipAt file.prefixBytes p) = 34) : routedHead file ctx p = .string := by
  have noOpen : ScalarExpression.symbol file.prefixBytes p 40 = 0 := by
    simp [ScalarExpression.symbol, show ScalarExpression.skip file.prefixBytes p = skipAt file.prefixBytes p from rfl, quote]
  simp [routedHead, operandKind, classificationStart, noOpen, positive, Nat.not_lt.mpr bound, quote]

private theorem image_kind {file : OriginalFile} {ctx : ParseContext} {frame p flow initials e}
    (dom : BooleanFrame file.prefixBytes frame ctx) (bound : p ≤ file.prefixBytes.length + 1)
    (src : ImageReading file.prefixBytes ctx.names (ctx.readingNames flow) (ctx.integerHidden file.prefixBytes)
      p e ctx.arrayTable initials ctx.elaborating) : routedHead file ctx p = .string := by
  let text := file.prefixBytes
  change p ≤ text.length + 1 at bound
  change ImageReading text ctx.names (ctx.readingNames flow) (ctx.integerHidden text) p e ctx.arrayTable initials ctx.elaborating at src
  let first := skipAt text p
  let last := fixedAfter text first "integer" true
  have typed : last ≠ 0 := src.typePresent
  have source : fixedAfter text p "integer" true ≠ 0 := by
    change fixedAfter text (skipAt text p) "integer" true ≠ 0 at typed
    rwa [fixedAfter_skipped bound] at typed
  have finish : fixedAfter text p "integer" true = last := (fixedAfter_skipped bound _ _).symm
  obtain ⟨bytes, id⟩ := fixedIdentifier_source bound (by decide) source
  rw [finish] at id
  change Named.IdentifierAt text first bytes last at id
  have bounds := Named.identifier_bounds id
  have firstNZ : first ≠ 0 := (fixedAfter_fields bound source).1
  have firstPos := Nat.pos_of_ne_zero firstNZ
  have spelled : Named.nameIs text first last ("integer".toList.map Char.toNat) = true := by
    rw [Compose.Expressions.nameIs_fixedAfter_of_identifier text first last bytes "integer" firstPos id]
    exact decide_eq_true rfl
  have zero : BooleanBindings.lookup text ctx.booleanNames first last = 0 := visible_integer_unbound src.visible spelled
  have noScalar : ScalarExpression.lookup text ctx.scalarNames first last = 0 := by
    have missing := src.scalarClear
    change ScalarExpression.lookup text (ScalarMetadata.readingNames ctx.scalarNames ctx.declarationCount flow) first last = 0 at missing
    rwa [ScalarMetadata.readingNames_lookup] at missing
  have afterBound : last ≤ text.length + 1 := fixedAfter_result_bound _ _ "integer" true (by decide)
  have tick : fixedAfter text last "'" false ≠ 0 := by
    intro missing
    have has := src.attributePositive
    change skipAt text (fixedAfter text last "'" false) ≠ 0 at has
    simp [missing, skipAt] at has
  have fields := fixedAfter_fields afterBound tick
  have fit : skipAt text last + 1 ≤ text.length + 1 := fields.2.1
  have marked := fields.2.2.1
  simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at marked
  have eq := marked.1.2 ⟨0, by decide⟩
  change lowercase (Cursor.byteAt text (skipAt text last + 0)) = 39 at eq
  rw [Nat.add_zero] at eq
  have raw := lowercase_symbol (by decide) eq
  have tickAt : ScalarExpression.SymbolAt text last 39 (skipAt text last + 1) := ⟨fields.1, by change skipAt text last ≤ text.length; omega, raw, rfl⟩
  have tickPresent := (ScalarExpression.symbolAt_iff.mp tickAt).1
  have ref : QualifiedNames.At text p ⟨first, last, 0, 0⟩ :=
    .bare firstPos id (fun dot => by have both := dot.2.2.1; change Cursor.byteAt text (skipAt text last) = 46 at both; omega)
  have read : QualifiedNames.read text first = ⟨first, last, 0, 0⟩ :=
    (QualifiedNames.read_skipped text p).trans (QualifiedNames.read_complete ref)
  have lowerI : lowercase (Cursor.byteAt text first) = 105 := by
    have spelling := spelled
    simp only [Named.nameIs, Bool.and_eq_true, decide_eq_true_eq] at spelling
    have letter := spelling.2 ⟨0, by decide⟩
    change lowercase (Cursor.byteAt text (first + 0)) = 105 at letter
    simpa only [Nat.add_zero] using letter
  have letter : 65 ≤ Cursor.byteAt text first := by unfold lowercase at lowerI; split at lowerI <;> omega
  have low : ∀ c, c < 65 → Cursor.byteAt text first ≠ c := by intro c hi; omega
  have noNum : ¬ ((48 ≤ Cursor.byteAt text first ∧ Cursor.byteAt text first ≤ 57) ∨
      Cursor.byteAt text first = 43 ∨ Cursor.byteAt text first = 45) := by omega
  have noOpen : ScalarExpression.symbol text p 40 = 0 := by
    simp [ScalarExpression.symbol, show ScalarExpression.skip text p = first from rfl, low 40 (by decide)]
  have noNot : fixedAfter text first "not" true = 0 := by
    apply Classical.byContradiction
    intro negated
    have check := (fixedAfter_fields (by have := ScalarExpression.skip_bounds text p bound; exact this.2) negated).2.2.1
    simp only [fixedAt, Bool.and_eq_true, decide_eq_true_eq] at check
    have n := check.1.2 ⟨0, by decide⟩
    change lowercase (Cursor.byteAt text (skipAt text first + 0)) = 110 at n
    have stable : skipAt text first = first := QualifiedNames.skip_idempotent text p
    rw [Nat.add_zero, stable] at n
    omega
  have other {word : Source} (different : word.length ≠ 7) : Named.nameIs text first last word = false := by
    apply Bool.eq_false_iff.mpr
    intro same
    have length : last - first = 7 := (decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp spelled).1)
    have length' := decide_eq_true_iff.mp (Bool.and_eq_true_iff.mp same).1
    omega
  have noAbs := other (word := [97, 98, 115]) (by decide)
  have noTrue := other (word := [116, 114, 117, 101]) (by decide)
  have noFalse := other (word := [102, 97, 108, 115, 101]) (by decide)
  have noFlag : booleanAtomAfter text ctx first = 0 := by
    simp [booleanAtomAfter, ScalarExpression.readReference, read, dom.strings, dom.arrays, dom.types,
      noScalar, zero, noTrue, noFalse, lookupName, lookupFrom, lookupList, ArrayBindings.lookup,
      ArrayBindings.lookupFrom, ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]
  have atName : nameKind file ctx noFunctions ⟨0,0⟩ first = .string := by
    change Named.nameIs text first last [105, 110, 116, 101, 103, 101, 114] = true at spelled
    dsimp only [text] at read noScalar typed noAbs spelled noFlag tickPresent
    simp [nameKind, noFunctions, objectKind, read, noScalar, typed, noAbs, spelled, dom.strings, dom.arrays, dom.types,
      noFlag, tickPresent, lookupName, lookupFrom, lookupList, ArrayBindings.lookup, ArrayBindings.lookupFrom,
      ArrayBindings.lookupType, ArrayBindings.lookupTypeFrom]
  change operandKind file ctx noFunctions ⟨0,0⟩ p = .string
  have start : classificationStart text p = some first := by simp [classificationStart, noOpen, first]
  rw [operandKind, start]
  have positive := firstNZ
  have inside : first ≤ text.length := by omega
  dsimp only [text] at inside noNum low noNot
  simpa only [positive, Nat.not_lt.mpr inside, or_self, noNum, low 34 (by decide), low 39 (by decide),
    noNot, ne_eq, not_true_eq_false, ↓reduceIte] using atName

/-- The first atom actually read by the String expression, with every leading
opening parenthesis retained at its original cursor. -/
private inductive StringHead (file : OriginalFile) (ctx : ParseContext) : Nat → Prop
  | atom {p} : routedHead file ctx p = .string → StringHead file ctx p
  | grouped {p} : ScalarExpression.SymbolAt file.prefixBytes p 40 (fixedAfter file.prefixBytes p "(" false) →
      StringHead file ctx (fixedAfter file.prefixBytes p "(" false) → StringHead file ctx p

private theorem value_head {file : OriginalFile} {ctx frame p flow initials e v}
    (dom : BooleanFrame file.prefixBytes frame ctx) (bound : p ≤ file.prefixBytes.length + 1)
    (read : ValueAt file.prefixBytes ctx.names p e v (ctx.readingNames flow) (ctx.integerHidden file.prefixBytes)
      ctx.arrayTable initials ctx.elaborating ctx.contextFirst) : StringHead file ctx p := by
  cases read with
  | literal pos within quote _ => exact .atom (quote_kind pos within quote)
  | reference _ _ _ _ _ member _ _ => exact False.elim (absent_binding (dom.strings ▸ member))
  | slice _ _ source => exact False.elim (absent_binding (dom.strings ▸ source.selected))
  | image _ _ _ source => exact .atom (image_kind dom bound source)

private theorem emitted_head {file : OriginalFile} {ctx frame flow initials} {st : ExpressionState} {output}
    (dom : BooleanFrame file.prefixBytes frame ctx) (bound : st.position ≤ file.prefixBytes.length + 1)
    (need : st.needOperand = true) (none : fixedAfter file.prefixBytes st.position "(" false = 0)
    (emitted : EmissionAt file.prefixBytes ctx.names st output (ctx.readingNames flow) (ctx.integerHidden file.prefixBytes)
      ctx.arrayTable initials ctx.elaborating ctx.contextFirst) : StringHead file ctx st.position := by
  rw [EmissionAt, ite_eq_left ⟨need, none⟩] at emitted
  obtain ⟨atom, read, _⟩ := emitted
  exact value_head dom bound read

private theorem tail_head {file : OriginalFile} {ctx frame flow initials} {st : ExpressionState} {e result}
    (dom : BooleanFrame file.prefixBytes frame ctx)
    (source : ExpressionTailAt file.prefixBytes ctx.names st e result (ctx.readingNames flow) (ctx.integerHidden file.prefixBytes)
      ctx.arrayTable initials ctx.elaborating ctx.contextFirst)
    (bound : st.position ≤ file.prefixBytes.length + 1) (need : st.needOperand = true) (unfinished : st.complete = false) :
    StringHead file ctx st.position := by
  let text := file.prefixBytes
  let step := fun state => expressionStep text ctx.names state (ctx.readingNames flow) (ctx.integerHidden text)
    ctx.arrayTable initials ctx.elaborating ctx.contextFirst
  have opening {state : ExpressionState} (nz : state.position ≠ 0) (openState : state.complete = false)
      (need : state.needOperand = true) (starts : fixedAfter text state.position "(" false ≠ 0) :
      step state = {state with position := fixedAfter text state.position "(" false, depth := state.depth + 1} := by
    simp [step, expressionStep, nz, openState, need, starts]
  induction source with
  | done _ complete => simp [unfinished] at complete
  | @last state _ nz openState _ ends emitted =>
    by_cases starts : fixedAfter text state.position "(" false = 0
    · exact emitted_head dom bound need starts emitted
    · change (step state).complete = true at ends
      rw [opening nz openState need starts] at ends
      exact False.elim (Bool.noConfusion (openState.symm.trans ends))
  | @next state _ _ _ nz openState _ nextOpen _ emitted _ ih =>
    by_cases starts : fixedAfter text state.position "(" false = 0
    · exact emitted_head dom bound need starts emitted
    · have afterEq := opening nz openState need starts
      have tok : ScalarExpression.SymbolAt text state.position 40 (fixedAfter text state.position "(" false) :=
        fixedSymbol_source (byte := '(') bound (by unfold OrdinarySymbol; decide) starts
      have child : StringHead file ctx (step state).position := by
        apply ih
        · change (step state).position ≤ text.length + 1
          rw [afterEq]; exact fixedAfter_result_bound _ _ "(" false (by decide)
        · change (step state).needOperand = true
          rw [afterEq]; exact need
        · exact nextOpen
      rw [afterEq] at child
      exact .grouped tok child

private theorem StringHead.not_integer {file ctx p} (source : StringHead file ctx p) :
    routedHead file ctx p ≠ .integer := by
  induction source with
  | atom kind => simp [kind]
  | grouped tok inner ih =>
    rcases group_routing (ctx := ctx) (cat := noFunctions) (mask := ⟨0,0⟩) tok with mark | equal
    · rw [routedHead, mark]; decide
    · simpa only [routedHead, operandKind, equal] using ih

private theorem group_condition {text : Source} {state p} (bound : p ≤ text.length + 1)
    (tok : ScalarExpression.SymbolAt text p 40 (fixedAfter text p "(" false))
    (present : (closedReader .factor text state p).after ≠ 0) :
    (closedReader .condition text state (fixedAfter text p "(" false)).after ≠ 0 := by
  have op := (ScalarExpression.symbolAt_iff.mp tok).2
  have pos := Compose.Expressions.model_fixed_input_nonzero text _ "(" false op
  have noNot : fixedAfter text p "not" true = 0 := by
    apply Classical.byContradiction
    intro negated
    obtain ⟨_, named⟩ := fixedIdentifier_source bound (by decide) negated
    have byte := tok.2.2.1
    change Cursor.byteAt text (skipAt text p) = 40 at byte
    cases named with
    | identifier _ letter _ => simp [byte, Named.letter] at letter
  rw [closed_stage_equation _ _ _ _ bound] at present
  change (factorStep modelImports (closedReader .primary) text state p).after ≠ 0 at present
  simp only [factorStep, modelImports, noNot, ne_eq, not_true_eq_false, ↓reduceIte] at present
  rw [closed_stage_equation _ _ _ _ bound] at present
  change (primaryStep modelImports (closedReader .condition) text state p).after ≠ 0 at present
  simp only [primaryStep, modelImports, pos, op, ne_eq, not_false_eq_true, ↓reduceIte] at present
  exact Compose.Expressions.model_fixed_input_nonzero _ _ ")" false present

private theorem StringHead.excludes_factor {file ctx frame p} (dom : BooleanFrame file.prefixBytes frame ctx)
    (source : StringHead file ctx p) (bound : p ≤ file.prefixBytes.length + 1) :
    (closedReader .factor file.prefixBytes frame p).after = 0 := by
  apply Classical.byContradiction
  intro hit
  induction source with
  | atom kind =>
    have actual := boolean_operand dom (cat := noFunctions) rfl ⟨0,0⟩ bound hit
    exact RelationKind.noConfusion (kind.symm.trans actual)
  | @grouped p tok inner ih =>
    let start := fixedAfter file.prefixBytes p "(" false
    have limited : start ≤ file.prefixBytes.length + 1 := fixedAfter_result_bound _ _ "(" false (by decide)
    have condRead := group_condition bound tok hit
    rw [closed_stage_equation _ _ _ _ limited] at condRead
    change (runCondition (closedReader .relation) file.prefixBytes frame start).after ≠ 0 at condRead
    dsimp only [runCondition] at condRead
    split at condRead
    · exact condRead rfl
    · rename_i relation
      rw [closed_stage_equation _ _ _ _ limited] at relation
      change (relationStep modelImports (closedReader .factor) file.prefixBytes frame start).after ≠ 0 at relation
      dsimp only [relationStep, modelImports] at relation
      split at relation
      · rename_i scalar
        obtain ⟨e, read⟩ := ScalarExpression.read_sound limited scalar.1
        rw [← dom.scalars] at read
        exact inner.not_integer (scalar_operand (cat := noFunctions) rfl ⟨0,0⟩ dom.scalarRows read)
      · split at relation
        · exact relation rfl
        · rename_i factor
          exact ih limited factor

/-- An accepted original static Boolean factor has no successful legacy String
left operand. Every grouped String prefix is traced to an actual literal or
visible Integer'Image before the two readings are compared. -/
theorem string_excluded {file : OriginalFile} {ctx : ParseContext} {frame : ParserState}
    (dom : BooleanFrame file.prefixBytes frame ctx) {p : Nat} (bound : p ≤ file.prefixBytes.length + 1)
    (present : (closedReader .factor file.prefixBytes frame p).after ≠ 0)
    (flow : ActiveFlow) (initials : ArrayBindings.Initials := []) :
    (readStringInFlow file.prefixBytes ctx p flow initials).after = 0 := by
  apply Classical.byContradiction
  intro accepted
  obtain ⟨e, original⟩ := expressionAt_sound file.prefixBytes ctx.names p accepted
  exact present ((tail_head dom original bound rfl rfl).excludes_factor dom bound)

end Silver.ScalarFunctions.Initializers.PackageNoCalls.Classifier
