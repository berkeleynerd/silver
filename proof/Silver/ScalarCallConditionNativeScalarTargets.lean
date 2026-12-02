module

public import Silver.ScalarCallConditionNativeScalarGuard
public import Silver.ScalarCallNativeInputMeaning

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Predicate ScalarExpression

/-- A call cannot be a scalar variable name. This projection is used only to
check the unqualified or qualified reference ending at the operand's cursor. -/
private def targetSubject (v : Parsed IntegerOperand) : ScalarExpression.Parsed :=
  ⟨v.after, v.value.term.callFree.getD (.literal 0)⟩

private abbrev Span (text : Source) (ctx : ParseContext) (p : Nat) (v : Parsed IntegerOperand) :=
  Predicate.GuardReading text ctx p (targetSubject v)

private theorem unary_target (ctx : ParseContext) (op : UnaryOperator) (v : Parsed IntegerOperand) (after : Nat) :
    guardTarget ctx (targetSubject (v.unary (.unary op) after)).expression = 0 := by
  cases h : v.value.term.callFree <;> cases op <;> simp [targetSubject, Parsed.unary, IntegerOperand.callFree,
    UnaryOperator.expression, guardTarget, h]

private theorem binary_target (ctx : ParseContext) (op : BinaryOperator) (l r : Parsed IntegerOperand) :
    guardTarget ctx (targetSubject (l.binary (.binary op) r)).expression = 0 := by
  cases a : l.value.term.callFree <;> cases b : r.value.term.callFree <;> cases op <;>
    simp [targetSubject, Parsed.binary, IntegerOperand.callFree, BinaryOperator.expression, guardTarget, a, b]

private theorem indexed_target (ctx : ParseContext) (target : ArrayBindings.Binding) (v : Parsed IntegerOperand) (after : Nat) :
    guardTarget ctx (targetSubject (v.unary (.indexed target.viewDescriptor) after)).expression = 0 := by
  cases h : v.value.term.callFree <;> simp [targetSubject, Parsed.unary, IntegerOperand.callFree, guardTarget, h]

private theorem chain_span {text : Source} {ctx : ParseContext} {p : Nat}
    {ops : OperatorGrammar text BinaryOperator} {g : Grammar text IntegerOperand} {l r : Parsed IntegerOperand}
    (walk : TailAt ops g IntegerOperand.binary l r) (bound : l.after ≤ text.length + 1)
    (head : Span text ctx p l) : Span text ctx p r := by
  induction walk with
  | stop => exact head
  | @next left after op right _ token operand _ ih =>
    have mark := ops.bounds bound token
    have endRight := g.bounds mark.2 operand
    have afterHead := Nat.lt_trans mark.1 endRight.1
    apply ih endRight.2
    exact ⟨(head.later right.after afterHead).trans (binary_target ctx op left right).symm,
      fun finish past => head.later finish (Nat.lt_trans afterHead past), head.notDot⟩

private theorem integer_span {text : Source} {ctx : ParseContext} {g : Grammar text IntegerOperand}
    (leaf : ∀ p v, p ≤ text.length + 1 → g.At p v → Span text ctx p v)
    {p sign v} (limit : p ≤ text.length + 1) (original : (integers g sign).At p v) : Span text ctx p v := by
  have factor : ∀ {p v}, p ≤ text.length + 1 → (factors g).At p v → Span text ctx p v := by
    intro entry value bounded parsed
    cases parsed with
    | primary _ read => exact leaf _ _ bounded read
    | @absolute after inner word read =>
      have finish := (g.bounds word.bounds.2 read).1
      exact GuardReading.after_abs word finish (leaf _ _ word.bounds.2 read).notDot
        (unary_target ctx .absolute inner inner.after)
  have term : ∀ {p v}, p ≤ text.length + 1 → (terms g).At p v → Span text ctx p v := by
    rintro entry endValue bounded ⟨first, read, tail⟩
    exact chain_span tail ((factors g).bounds bounded read).2 (factor bounded read)
  obtain ⟨first, signed, tail⟩ := original
  apply chain_span tail ((signedTerms (terms g) sign).bounds limit signed).2
  cases signed with
  | ordinary _ within _ read =>
    exact GuardReading.of_skipped (term (by omega) read)
  | minimum _ _ selected =>
    exact guard_signed (Or.inr selected.1) rfl
  | signed _ _ selected _ _ =>
    exact guard_signed selected (unary_target _ _ _ _)

private theorem selected_unbound {file : OriginalFile} {ctx catalog mask p} (chosen : integerCallGuard file ctx catalog mask ctx.scalarNames p = true)
    {v : ScalarExpression.Parsed} (zero : guardTarget ctx v.expression = 0) : GuardReading file.prefixBytes ctx p v := by
  unfold integerCallGuard at chosen
  obtain ⟨_, _, name, _, missing, _⟩ := of_decide_eq_true chosen
  have reference : readReference file.prefixBytes (skip file.prefixBytes p) = QualifiedNames.read file.prefixBytes p :=
    QualifiedNames.read_skipped _ _
  rw [reference] at name missing
  exact GuardReading.unbound (QualifiedNames.read_sound file.prefixBytes p name) missing zero

/-- Every admitted bare-target spelling is selected from the same scalar
table as its original mixed atom. A compound or delimited operand ends after
its first reference, including when a function is visible at the same site. -/
theorem integer_level_target {file : OriginalFile} {ctx : ParseContext} {catalog mask previous mode p v}
    (size : ctx.scalarNames.length ≤ ArrayBindings.scalarLimit) (bound : p ≤ file.prefixBytes.length + 1)
    (original : (integerLevel file ctx catalog mask ctx.scalarNames previous mode).At p v) :
    bareTarget file.prefixBytes ctx p v.after = operandTarget ctx v.value.term := by
  have spans : Span file.prefixBytes ctx p v := by
    refine integer_span ?_ bound original
    intro q parsed bounded primary
    cases primary with
    | @grouped opening inner closed first _ _ =>
      have byte := first.2.2.1
      exact GuardReading.nonletter (unary_target ctx .grouped inner closed) (by rw [byte]; decide) (by rw [byte]; decide)
    | atom _ reader =>
      cases parsed, reader using PrimaryAt.casesOn (kind := .integer) with
      | call selected _ => exact selected_unbound selected rfl
      | leaf _ element =>
        cases element with
        | leaf ordinary =>
          cases ordinary.2 with
          | ordinary source => exact GuardReading.atom size (fun _ _ _ _ => rfl) source
          | shape _ source =>
            cases source with
            | read positive name missing _ _ tick _ _ _ =>
              exact GuardReading.delimited positive name missing tick (by decide) rfl
        | @indexed head index close _ opened _ _ =>
          obtain ⟨ref, read, allowed, _, _⟩ := opened
          have bare := allowed.2.1
          have missing := allowed.2.2.1
          apply GuardReading.unbound read _ (indexed_target ctx head.item index close)
          cases read with
          | bare => exact missing
          | qualified positive _ _ _ _ => exact False.elim (Nat.ne_of_gt positive bare)
  have result := spans.target
  cases h : v.value.term.callFree <;> simpa only [targetSubject, operandTarget, h, Option.getD, guardTarget] using result

/-- The complete reached reader chooses the same original bare scalar at each
admitted operand, including calls nested in a group or an array subscript. -/
theorem reached_integer_target {file : OriginalFile} {ctx : ParseContext}
    {catalog mask model bodies lengths mode facts p v}
    (size : ctx.scalarNames.length ≤ ArrayBindings.scalarLimit) (bound : p ≤ file.prefixBytes.length + 1)
    (original : ((reachedSource file ctx catalog mask model bodies lengths).integer mode facts).At p v) :
    bareTarget file.prefixBytes ctx p v.after = operandTarget ctx v.value.term := by
  have included := (reachedSource_unfold (file := file) (ctx := ctx) (catalog := catalog)
    (mask := mask) (model := model) (bodies := bodies) (lengths := lengths)).1.integer mode facts (Nat.zero_le p) bound original
  exact integer_level_target (file := file) (catalog := catalog) (mask := mask)
    (previous := (reachedSource file ctx catalog mask model bodies lengths).atFlow ctx mask model bodies facts)
    (mode := mode) size bound included.1

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
