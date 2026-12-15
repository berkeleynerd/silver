module

public import Silver.ProtectedActionOperands
public import Silver.ProtectedActionCallHeads
public import Silver.ScalarCallReachedDepth
public import Silver.ScalarInitializerLengthRelations

@[expose] public section

namespace Silver.Packages.ProtectedObjects.ActionExpressions
open Compose Predicate ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.Initializers

def ParsedOnly {α : Type} (allowed : α → Bool) (value : Mixed.Parsed α) : Prop :=
  allowed value.value.term = true ∧ value.value.entries = []

def GrammarOnly (grammar : Grammar text α) (allowed : α → Bool) : Prop :=
  ∀ {position value}, grammar.At position value → ParsedOnly allowed value

def ConditionOnly (grammar : ConditionGrammar text) : Prop :=
  ∀ {facts position value}, grammar.At facts position value → ParsedOnly actionBoolean value.original

structure ReadersOnly {text : Source} (readers : ReachedReaders text) : Prop where
  integer : ∀ mode facts, GrammarOnly (readers.integer mode facts) actionInteger
  condition : ∀ mode, ConditionOnly (readers.condition mode)

private theorem append_empty {a b : List α} (left : a = []) (right : b = []) : a ++ b = [] := by
  rw [left, right]
  rfl

theorem chain {text : Source} {tokens : OperatorGrammar text σ} {first next : Grammar text α}
    {op : σ → α → α → α} {allowed : α → Bool}
    (head : GrammarOnly first allowed) (rest : GrammarOnly next allowed)
    (combine : ∀ k a b, allowed a = true → allowed b = true → allowed (op k a b) = true) :
    GrammarOnly (Mixed.chain tokens first next op) allowed := by
  rintro position result ⟨initial, parsed, tail⟩
  have accepted := head parsed
  clear parsed
  induction tail with
  | stop => exact accepted
  | next token child _ ih =>
    have right := rest child
    exact ih ⟨combine _ _ _ accepted.1 right.1, append_empty accepted.2 right.2⟩

theorem groups {text : Source} {head child : Grammar text α} {group : α → α} {allowed : α → Bool}
    (base : GrammarOnly head allowed) (nested : GrammarOnly child allowed)
    (wrap : ∀ a, allowed a = true → allowed (group a) = true) :
    GrammarOnly (Mixed.groups head child group) allowed := by
  intro position value source
  cases source with
  | atom _ parsed => exact base parsed
  | grouped _ parsed _ => exact ⟨wrap _ (nested parsed).1, (nested parsed).2⟩

theorem factors {text : Source} {grammar : Grammar text IntegerOperand}
    (base : GrammarOnly grammar actionInteger) : GrammarOnly (Mixed.factors grammar) actionInteger := by
  intro position value source
  cases source with
  | primary _ parsed => exact base parsed
  | absolute _ parsed => exact ⟨(base parsed).1, (base parsed).2⟩

theorem integers {text : Source} {grammar : Grammar text IntegerOperand}
    (base : GrammarOnly grammar actionInteger) (sign : Bool) :
    GrammarOnly (Mixed.integers grammar sign) actionInteger := by
  have combine (op : BinaryOperator) (a b) (one : actionInteger a = true) (two : actionInteger b = true) :
      actionInteger (.binary op a b) = true := Bool.and_eq_true_iff.mpr ⟨one, two⟩
  have term : GrammarOnly (terms grammar) actionInteger := chain (factors base) (factors base) combine
  have signed : GrammarOnly (signedTerms (terms grammar) sign) actionInteger := by
    intro position value source
    cases source with
    | ordinary _ _ _ parsed => exact term parsed
    | minimum => exact ⟨rfl, rfl⟩
    | signed _ _ _ _ parsed => exact ⟨(term parsed).1, (term parsed).2⟩
  intro position value parsed
  exact chain (tokens := integerOperators text .adding) signed term combine parsed

theorem objects (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask : PackageBindings.NameSpan) : GrammarOnly (Mixed.objects text names arrays mask) actionInteger := by
  intro position value source
  cases source with
  | ordinary original => cases original <;> exact ⟨rfl, rfl⟩
  | shape => exact ⟨rfl, rfl⟩

theorem elements {text : Source} {component : Mixed.Component α} {names table mask contextMask mode}
    {base : Grammar text α} {index : Grammar text IntegerOperand} {allowed : α → Bool}
    (empty : table.items = []) (leaves : GrammarOnly base allowed) :
    GrammarOnly (elementsOf component names table mask contextMask mode base index) allowed := by
  intro position value source
  cases source with
  | leaf parsed => exact leaves parsed
  | indexed _ original _ _ =>
    obtain ⟨ref, _, available, _, _⟩ := original
    have absent : Mixed.arrayIndex text table ref = 0 := by
      unfold Mixed.arrayIndex
      rw [empty]
      rfl
    exact False.elim (available.2.2.2.2.2.1 absent)

theorem integer_level {file : OriginalFile} {ctx catalog mask names} {previous : Readers file.prefixBytes}
    (locked : catalog.role = .protectedAction) (empty : ctx.arrayNames = [])
    (nested : ∀ mode, GrammarOnly (previous.integer mode) actionInteger) (mode) :
    GrammarOnly (integerLevel file ctx catalog mask names previous mode) actionInteger := by
  apply integers
  refine groups (allowed := actionInteger) (group := IntegerOperand.unary .grouped) ?_ (nested mode) (fun _ h => h)
  intro position value source
  have leaf := (ActionCallHeads.primary_leaf locked source).2
  apply elements (component := integerComponent) (table := ctx.arrayTable) empty ?_ leaf
  intro position value original
  exact objects file.prefixBytes names ctx.arrayTable mask original.2

private theorem boolean_atom {text ctx position condition after}
    (source : BooleanAtomAt text ctx position condition after) : scalarCondition condition = true := by
  cases source <;> rfl

theorem flags {file : OriginalFile} {ctx catalog mask facts mode args indices}
    (locked : catalog.role = .protectedAction) (empty : ctx.arrayNames = []) :
    GrammarOnly (flagLeaves file ctx catalog mask facts mode args indices) actionBoolean := by
  intro position value source
  change (flagGrammar _ _ _ _ _ _ _ _ (flagKind file ctx catalog mask position)).At _ _ at source
  cases choice : flagKind file ctx catalog mask position <;> rw [choice] at source
  · contradiction
  · obtain ⟨condition, _, original, rfl⟩ := source
    exact ⟨boolean_atom original, rfl⟩
  · exact elements (component := booleanComponent) (table := ctx.arrayTable)
      (base := emptyGrammar file.prefixBytes) empty (fun h => False.elim h) source
  · obtain ⟨call, original, _⟩ := source
    exact False.elim (ActionCallHeads.no_written_call locked original)

theorem condition_groups {text : Source} {leaf child : ConditionGrammar text}
    (base : ConditionOnly leaf) (nested : ConditionOnly child) : ConditionOnly (conditionGroups leaf child) := by
  intro facts position value source
  cases source with
  | atom _ original => exact base original
  | group _ original _ => exact ⟨(nested original).1, (nested original).2⟩

theorem condition_factors {text : Source} {grammar : ConditionGrammar text} (base : ConditionOnly grammar) :
    ConditionOnly (conditionFactors grammar) := by
  intro facts position value source
  cases source with
  | primary _ original => exact base original
  | negated _ original => exact ⟨(base original).1, (base original).2⟩

theorem comparisons {text : Source} {grammar : ConditionGrammar text} (base : ConditionOnly grammar) :
    ConditionOnly (conditionComparisons grammar) := by
  intro facts position value source
  cases source with
  | single original _ => exact base original
  | compared left _ _ right => exact ⟨Bool.and_eq_true_iff.mpr ⟨(base left).1, (base right).1⟩,
      append_empty (base left).2 (base right).2⟩

theorem integer_relations {text : Source} {grammar : Grammar text IntegerOperand}
    (base : GrammarOnly grammar actionInteger) : GrammarOnly (relations grammar integerRelation) actionBoolean := by
  intro position value source
  cases source with
  | single _ _ impossible => contradiction
  | compared left _ selected right =>
    cases selected
    exact ⟨Bool.and_eq_true_iff.mpr ⟨(base left).1, (base right).1⟩, append_empty (base left).2 (base right).2⟩

private theorem condition_tail {text : Source} {grammar : ConditionGrammar text}
    (base : ConditionOnly grammar) {start facts previous left result}
    (tail : ReachedTailAt (text := text) grammar.At start facts previous left result)
    (accepted : ParsedOnly actionBoolean left.original) : ParsedOnly actionBoolean result.original := by
  induction tail with
  | stop => exact accepted
  | @next previous left next op right final token permitted child allowed tail ih =>
    have right := base child
    apply ih
    constructor
    · cases op <;> exact Bool.and_eq_true_iff.mpr ⟨accepted.1, right.1⟩
    · exact append_empty accepted.2 right.2

theorem condition_chain {text : Source} {grammar : ConditionGrammar text} (base : ConditionOnly grammar) :
    ConditionOnly (conditionChain grammar) := by
  rintro facts position value ⟨head, original, tail⟩
  exact condition_tail base tail (base original)

theorem lengths {text : Source} {ctx : ParseContext} (empty : ctx.names = []) :
    ConditionOnly (initializerLengths text ctx) := by
  rintro facts position value ⟨_, _, left, _, _⟩
  obtain ⟨item, present⟩ := (lengthAt_readable left).1
  simp [empty, Bindings.BindingEnvironment.shape, Bindings.BindingEnvironment.get] at present

theorem level {file : OriginalFile} {ctx catalog mask model bodies lengthGrammar}
    {previous : ReachedReaders file.prefixBytes}
    (locked : catalog.role = .protectedAction) (empty : ctx.arrayNames = []) (pure : ctx.pure = true)
    (effects : ctx.argumentEffectsAllowed = false) (lengths : ConditionOnly lengthGrammar)
    (prior : ReadersOnly previous) :
    ReadersOnly (reachedLevel file ctx catalog mask model bodies lengthGrammar previous) := by
  let args := fun facts => previous.atFlow ctx mask model bodies facts
  let ints := fun mode facts => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args facts) mode)
  have integer (mode facts) : GrammarOnly (ints mode facts) actionInteger :=
    fun source => integer_level locked empty (fun mode => prior.integer mode facts) mode source.1
  refine ⟨integer, ?_⟩
  intro mode
  apply condition_chain
  intro facts position value source
  let leaf := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode) (previous.integer .noElements) model bodies
  have base : ConditionOnly leaf := fun read => flags locked empty read.1
  have fallback : ConditionOnly (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) := by
    rintro facts position value (read | ⟨_, valid⟩)
    · exact base read
    · exact False.elim (Bool.noConfusion (effects.symm.trans valid.2.1))
  have primary : ConditionOnly (conditionGroups (leaf.fallback (validityPrimary file.prefixBytes ctx mask))
      (previous.condition mode)) := condition_groups fallback (prior.condition mode)
  cases choice : relationKind file ctx catalog mask position
  all_goals simp only [ConditionGrammar.selected, choice] at source
  · exact comparisons (condition_factors primary) source
  · exact integer_relations (integer mode facts) source.1
  · exact False.elim (Bool.noConfusion (pure.symm.trans source.1))
  · exact False.elim (Bool.noConfusion (pure.symm.trans source.1))
  · exact lengths source

/-- Every recursive read uses the protected catalogue. Successful scalar
expressions therefore have no call entries, array access, text relation or
argument-validity observation, including unexecuted short-circuit operands. -/
theorem source {file : OriginalFile} {ctx catalog mask model bodies lengthGrammar}
    (locked : catalog.role = .protectedAction) (empty : ctx.arrayNames = []) (pure : ctx.pure = true)
    (effects : ctx.argumentEffectsAllowed = false) (lengths : ConditionOnly lengthGrammar) :
    ReadersOnly (reachedSource file ctx catalog mask model bodies lengthGrammar) := by
  have depth (n : Nat) : ReadersOnly (reachedDepth file ctx catalog mask model bodies lengthGrammar n) := by
    induction n with
    | zero => exact ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩
    | succ n ih => exact level locked empty pure effects lengths ih
  exact depth _

end Silver.Packages.ProtectedObjects.ActionExpressions
