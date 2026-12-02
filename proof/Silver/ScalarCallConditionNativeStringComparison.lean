module

public import Silver.ScalarCallConditionNativeStringCursor

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate ScalarReadEffects OutputStatement

private abbrev scan {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) := NativeText.expression text origin.names.elaborating (StringWalk.atomAt origin g bodies flow)

private theorem selected_comparison {text p next op} (bound : p ≤ List.length text + 1) (token : (comparisons text).At p next op) :
    comparisonAt text p = ⟨next,op⟩ := by
  have found := ((comparisons text).recognizes bound).mpr token
  rw [comparisons_eq] at found
  dsimp only at found
  split at found
  · contradiction
  · have equal := Option.some.inj found
    cases actual : comparisonAt text p with
    | mk after operator => rw [actual] at equal; cases equal; rfl

private theorem string_operator {op : Comparison} {selected : TextOperator} (choice : textOperator .string op = some selected) :
    (op = .eq ∧ selected = .string false) ∨ (op = .ne ∧ selected = .string true) := by
  cases op <;> simp_all [textOperator]

private theorem source_awake {text ctx g kind p z t} (source : TextSyntax text ctx g kind p z t) (string : kind = .string) : p ≠ 0 := by
  induction source with
  | stringLiteral first _ _ => rintro rfl; exact first rfl
  | stringName name _ _ | slice name _ _ _ _ _ _ _ _ _ =>
    rintro rfl
    exact (lookupName_found (name.selected ▸ name.positive)).1 rfl
  | image head _ _ => rintro rfl; exact head.typed.1 rfl
  | grouped token _ _ _ => rintro rfl; exact token.1 rfl
  | concatenate _ _ _ left _ => exact left rfl
  | characterLiteral | characterName | element => cases string

private structure FieldsMatch (origin : ReadEffects.Context) (v : Parsed TextReading) (size : LengthSummary) (raw : NativeText.Result) : Prop where
  cursor : raw.after = v.after
  named : raw.namedSeen = v.value.term.term.nonliteral
  length : summaryOf raw.toExpressionResult = size
  reads : raw.reads = textReads origin v

private theorem operand_match {file : OriginalFile} (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) (checker : Checker) (names : NamesBoundsValid origin.names.names)
    (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    (counted : ∀ q v, g.At q v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    {p v size} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (awake : p ≠ 0)
    (src : TextOperandAt origin.names g .string bodies flow p v size)
    (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (length : v.value.term.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow = some size)
    (capacity : size.staticLength ≤ maxSourceLength) (prefixes : StringPrefixes.operand origin.names.elaborating .string
      (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow v.value.term.term = true) :
    FieldsMatch origin v size (scan origin g bodies flow p) := by
  have cursor := original_string_cursor origin g bodies flow checker names counted awake bound src.source covered length capacity src.count
  simp only [prefixes,↓reduceIte] at cursor
  have span := ((textGrammar origin.names g .string).bounds bound src.source).1
  have pos : (scan origin g bodies flow p).after ≠ 0 := cursor ▸ (by omega)
  obtain ⟨other,row,_,named,mask⟩ := positive_string_fields origin g bodies flow names integers start bound pos
  let grammar := textGrammar origin.names g .string
  have same := Option.some.inj (((grammar.recognizes bound).mpr row.source).symm.trans ((grammar.recognizes bound).mpr src.source))
  cases same
  exact ⟨cursor,named,Option.some.inj (row.inferred.symm.trans src.inferred),mask⟩

private theorem string_pair_result {file : OriginalFile} (frame : Frame) (bytes : frame.text = file.prefixBytes)
    (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (flow : Flow) (facts : ActiveFlow)
    (names : NamesBoundsValid origin.names.names) (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    (counted : ∀ q v, g.At q v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    {p reading} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (pair : TextPairAt origin.names g .string bodies flow facts p reading) :
    stringBody.eval (fun _ q _ => scan origin g bodies flow q) frame p facts = accepted origin facts.count reading := by
  cases pair with
  | @compared left next op selected right a b lhs token pick rhs named fits prefixes =>
    let grammar := textGrammar origin.names g .string
    have awake := source_awake (textGrammar_original bound ((grammar.recognizes bound).mpr lhs.source)).source rfl
    have l := grammar.bounds bound lhs.source
    have m := (comparisons file.prefixBytes).bounds l.2 token
    have r := grammar.bounds m.2 rhs.source
    let checker := checkAt (expressionActualOps (callerAt origin.names)) (left.value.entries ++ right.value.entries) bodies
    obtain ⟨lc,rc⟩ := comparison_component_checks origin.names g bodies flow start bound m.2 (Nat.le_of_lt m.1) integers lhs.source rhs.source
    obtain ⟨leftTable,rightTable⟩ := text_pair_lengths origin.names g bodies flow start bound m.2 (Nat.le_of_lt m.1) integers lhs.source rhs.source
    obtain ⟨leftPrefix,rightPrefix⟩ := Bool.and_eq_true_iff.mp prefixes
    have lengthFits : fitsLengthSummary facts.path a = true ∧ fitsLengthSummary facts.path b = true := by
      rcases string_operator pick with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact Bool.and_eq_true_iff.mp fits
    have leftRaw := operand_match origin g bodies flow checker names integers counted start bound awake lhs lc
      (leftTable.symm.trans lhs.inferred) (fitsLengthSummary_static lengthFits.1) leftPrefix
    have rightRaw := operand_match origin g bodies flow checker names integers counted (by omega) m.2 (by omega) rhs rc
      (rightTable.symm.trans rhs.inferred) (fitsLengthSummary_static lengthFits.2) rightPrefix
    have tokenAt := selected_comparison l.2 token
    have nonzero : left.after ≠ 0 := by omega
    have nextPos : next ≠ 0 := by omega
    have later : ¬right.after ≤ p := by omega
    rcases string_operator pick with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      simp only [StringRelationBody.eval,stringBody,ModelPosition.eval,bytes,leftRaw.cursor,tokenAt,rightRaw.cursor,
        nonzero,nextPos,later,leftRaw.named,rightRaw.named,named,leftRaw.length,rightRaw.length,lengthFits.1,lengthFits.2,
        Bool.not_true,Bool.false_eq_true,ne_self_iff_false,false_and,and_false,or_self,↓reduceIte,
        TextOutcome.eval,TextPath.eval,model_union_reads,leftRaw.reads,rightRaw.reads,
        accepted,ConditionReading.result,Parsed.binary,textBranch]
      exact congrArg (fun mask => (⟨facts.count,_,mask⟩ : Result)) (effects_text_pair origin _ left right _ _).symm


private theorem admitted_prefix {text : Source} (origin : ReadEffects.Context) (g : Grammar text IntegerOperand)
    (bodies : Bodies) (flow : Flow) (checker : Checker) (names : NamesBoundsValid origin.names.names)
    (counted : ∀ q v, g.At q v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    {p v size} (bound : p ≤ text.length + 1) (src : TextOperandAt origin.names g .string bodies flow p v size)
    (covered : ComponentChecks origin.names bodies flow v.value.term.components checker)
    (length : v.value.term.term.inferLength (TextNames.ofBindings origin.names.names) (callerAt origin.names) checker flow = some size)
    (capacity : size.staticLength ≤ maxSourceLength) (positive : (scan origin g bodies flow p).after ≠ 0) :
    StringPrefixes.operand origin.names.elaborating .string (TextNames.ofBindings origin.names.names) (callerAt origin.names)
      checker flow v.value.term.term = true := by
  let grammar := textGrammar origin.names g .string
  have awake := source_awake (textGrammar_original bound ((grammar.recognizes bound).mpr src.source)).source rfl
  have cursor := original_string_cursor origin g bodies flow checker names counted awake bound src.source covered length capacity src.count
  apply Classical.byContradiction
  intro denied
  exact positive (cursor.trans (ite_eq_right denied))

private theorem native_string_pair {file : OriginalFile} (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) (facts : ActiveFlow) (names : NamesBoundsValid origin.names.names)
    (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    (counted : ∀ q v, g.At q v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) :
    let read := scan origin g bodies flow
    let left := read p
    let op := comparisonAt file.prefixBytes left.after
    let right := read op.after
    left.after ≠ 0 → op.after ≠ 0 → (op.operator = .eq ∨ op.operator = .ne) → p < right.after →
      (left.namedSeen || right.namedSeen) = true → fitsLengthSummary facts.path (summaryOf left.toExpressionResult) = true →
      fitsLengthSummary facts.path (summaryOf right.toExpressionResult) = true →
      ∃ result, TextPairAt origin.names g .string bodies flow facts p result := by
  dsimp only
  intro leftOk opOk selected rightOk named leftFits rightFits
  let read := scan origin g bodies flow
  let op := comparisonAt file.prefixBytes (read p).after
  obtain ⟨left,lhs,leftEnd,leftName,_⟩ := positive_string_fields origin g bodies flow names integers start bound leftOk
  let grammar := textGrammar origin.names g .string
  have first := grammar.bounds bound lhs.source
  have token : (comparisons file.prefixBytes).read left.after = some (op.after,op.operator) := by
    rw [comparisons_eq,← leftEnd,ite_eq_right opOk]
  have written := ((comparisons file.prefixBytes).recognizes first.2).mp token
  have mid := (comparisons file.prefixBytes).bounds first.2 written
  obtain ⟨right,rhs,_,rightName,_⟩ := positive_string_fields origin g bodies flow names integers
    (show file.first ≤ op.after by omega) mid.2 (Nat.ne_zero_of_lt rightOk)
  obtain ⟨lc,rc⟩ := comparison_component_checks origin.names g bodies flow start bound mid.2 (Nat.le_of_lt mid.1) integers lhs.source rhs.source
  obtain ⟨lt,rt⟩ := text_pair_lengths origin.names g bodies flow start bound mid.2 (Nat.le_of_lt mid.1) integers lhs.source rhs.source
  let checker := checkAt (expressionActualOps (callerAt origin.names)) (left.value.entries ++ right.value.entries) bodies
  have leftPrefix := admitted_prefix origin g bodies flow checker names counted bound lhs lc (lt.symm.trans lhs.inferred)
    (fitsLengthSummary_static leftFits) leftOk
  have rightPrefix := admitted_prefix origin g bodies flow checker names counted mid.2 rhs rc (rt.symm.trans rhs.inferred)
    (fitsLengthSummary_static rightFits) (Nat.ne_zero_of_lt rightOk)
  have used : (left.value.term.term.nonliteral || right.value.term.term.nonliteral) = true := by
    rw [← leftName,← rightName]
    exact named
  have chosen : ∃ unequal, textOperator .string op.operator = some (.string unequal) := by
    rcases selected with eq | ne
    · exact ⟨false,eq ▸ rfl⟩
    · exact ⟨true,ne ▸ rfl⟩
  obtain ⟨unequal,chosen⟩ := chosen
  exact ⟨_,.compared lhs written chosen rhs used (Bool.and_eq_true_iff.mpr ⟨leftFits,rightFits⟩)
    (Bool.and_eq_true_iff.mpr ⟨leftPrefix,rightPrefix⟩)⟩

private theorem true_of_no_failure (b : Bool) (clear : (!b) ≠ true) : b = true := by
  cases b <;> simp_all

/-- From the native String_Condition arm, both rejection and success agree
with the original reached text comparison. The cursor, count, joined read
mask and both outgoing paths are those of the two written operands. -/
theorem string_condition_projection {file : OriginalFile} (frame : Frame) (bytes : frame.text = file.prefixBytes)
    (origin : ReadEffects.Context) (g : Grammar file.prefixBytes IntegerOperand) (bodies : Bodies) (model : ActiveFlow → Flow)
    (facts : ActiveFlow) (names : NamesBoundsValid origin.names.names) (integers : g.Original (callerAt origin.names) ExpressionActual.integer)
    (counted : ∀ q v, g.At q v → v.value.term.readCount ≤ ScalarExpression.maxOperands)
    {p : Nat} (start : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1) (ordinary : origin.names.pure = false) :
    stringBody.eval (fun _ q _ => NativeText.expression file.prefixBytes origin.names.elaborating
      (StringWalk.atomAt origin g bodies (model facts)) q) frame p facts =
      project origin facts (readTextCondition origin.names g .string p facts model bodies) := by
  have same := @text_pair_at_iff file origin.names g .string bodies model facts p start bound ordinary integers
  cases found : readTextCondition origin.names g .string p facts model bodies with
  | some v => exact string_pair_result frame bytes origin g bodies (model facts) facts names integers counted start bound (same.mp found)
  | none =>
    change stringBody.eval _ frame p facts = invalid facts
    simp only [StringRelationBody.eval,stringBody,ModelPosition.eval,bytes]
    split
    · rfl
    rename_i left
    split
    · rfl
    rename_i token
    split
    · rfl
    rename_i reached
    let read := scan origin g bodies (model facts)
    let op := comparisonAt file.prefixBytes (read p).after
    let last := read op.after
    have advancing : p < last.after := Nat.lt_of_not_ge (fun ge => reached (Or.inl ge))
    have named : ((read p).namedSeen || last.namedSeen) = true := by
      exact true_of_no_failure _ (fun failed => reached (Or.inr (Or.inl failed)))
    have sizeL : fitsLengthSummary facts.path (summaryOf (read p).toExpressionResult) = true := by
      exact true_of_no_failure _ (fun failed => reached (Or.inr (Or.inr (Or.inl failed))))
    have sizeR : fitsLengthSummary facts.path (summaryOf last.toExpressionResult) = true := by
      exact true_of_no_failure _ (fun failed => reached (Or.inr (Or.inr (Or.inr failed))))
    have opGood : op.operator = .eq ∨ op.operator = .ne := by
      by_cases eq : op.operator = .eq
      · exact Or.inl eq
      · exact Or.inr (Classical.not_not.mp (fun ne => token (Or.inr ⟨eq,ne⟩)))
    obtain ⟨v,original⟩ := native_string_pair origin g bodies (model facts) facts names integers counted start bound
      left (fun no => token (Or.inl no)) opGood advancing named sizeL sizeR
    have success := same.mpr original
    rw [found] at success
    contradiction

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
