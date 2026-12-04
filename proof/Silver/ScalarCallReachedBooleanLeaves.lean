module

public import Silver.ScalarCallReachedScalar
public import Silver.ScalarCallReadCounts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Compose PackageBindings

noncomputable def ordinaryFlags (text : Source) (ctx : ParseContext) : Grammar text BooleanOperand where
  read := fun p =>
    if h : booleanAtomAfter text ctx p ≠ 0 then some (inheritedCondition (booleanAtomAfter text ctx p) (booleanAtom_sound h).1.choose)
    else none
  At := fun p r => ∃ cond, booleanAtomAfter text ctx p ≠ 0 ∧ BooleanAtomAt text ctx p cond (booleanAtomAfter text ctx p) ∧
    inheritedCondition (booleanAtomAfter text ctx p) cond = r
  recognizes := by
    intro p r _
    constructor
    · intro read
      split at read
      · rename_i present
        cases read; exact ⟨_, present, (booleanAtom_sound present).1.choose_spec, rfl⟩
      · contradiction
    · rintro ⟨cond, present, source, rfl⟩
      simp [dite_eq_left present, booleanAtom_unique (booleanAtom_sound present).1.choose_spec source]
  bounds := by
    rintro p r bounded ⟨cond, present, _, rfl⟩
    exact ⟨Native.booleanAtom_progress text ctx p bounded present, (booleanAtom_sound present).2⟩

private theorem flag_readable {text ctx p c after} (source : BooleanAtomAt text ctx p c after) :
    (BooleanOperand.existing c).Readable (callerAt ctx) := by
  cases source with
  | name _ found => exact Bool.or_eq_true_iff.mpr (Or.inr (BooleanBindings.lookup_initialized found))
  | literal => trivial

theorem ordinaryFlags_original (file : OriginalFile) (ctx : ParseContext) :
    (ordinaryFlags file.prefixBytes ctx).Original (callerAt ctx) ExpressionActual.boolean := by
  rintro p r _ _ ⟨c, _, source, rfl⟩
  exact PayloadFacts.atom rfl (flag_readable source)

inductive FlagKind | missing | object | component | function

/-- Match `Read_Boolean_Leaf` on its full lookup domain. Object/literal
selection precedes an unqualified array, which precedes a user function. -/
def flagKind (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan) (p : Nat) : FlagKind :=
  let ref := QualifiedNames.read file.prefixBytes p
  let head : NameSpan := if ref.qualifierFirst = 0 then ⟨ref.first, ref.after⟩ else ⟨ref.qualifierFirst, ref.qualifierAfter⟩
  if ref.after = 0 ∨ sameName file.text head mask ∨ sameName file.text head ⟨ctx.maskFirst, ctx.maskAfter⟩ then .missing
  else if booleanAtomAfter file.prefixBytes ctx p ≠ 0 then .object
  else if ref.qualifierFirst = 0 ∧ arrayIndex file.prefixBytes ctx.arrayTable ref ≠ 0 then .component
  else if catalog.role = .noUserCalls then .missing else .function

def flagElement (file : OriginalFile) (ctx : ParseContext) (facts : ActiveFlow) (mask : NameSpan)
    (mode : ScalarExpression.ArrayReadMode) (indices : Grammar file.prefixBytes IntegerOperand) : Grammar file.prefixBytes BooleanOperand :=
  elementsOf booleanComponent (ctx.readingNames facts) ctx.arrayTable mask ⟨ctx.maskFirst, ctx.maskAfter⟩ mode
    (emptyGrammar file.prefixBytes) (countedInteger indices 1)

/-- Once the original head and closing parenthesis match, the remaining syntax
test reserves the array prefix's operand. The integer retains its call table. -/
theorem flagElement_index_result {file : OriginalFile} {ctx : ParseContext} {facts mask mode}
    {indices : Grammar file.prefixBytes IntegerOperand} {p close : Nat} {h : ArrayHead} {v : Parsed IntegerOperand}
    (head : readArrayHead file.prefixBytes (ctx.readingNames facts) ctx.arrayTable mask
      ⟨ctx.maskFirst, ctx.maskAfter⟩ mode p true = some h)
    (index : indices.read h.opened = some v) (closed : ScalarExpression.symbol file.prefixBytes v.after 41 = close)
    (present : close ≠ 0) :
    (flagElement file ctx facts mask mode indices).read p =
      if v.value.term.readCount + 1 ≤ ScalarExpression.maxOperands then
        some (v.unary (.indexed h.item.booleanDescriptor) close) else none := by
  simp only [flagElement, elementsOf, emptyGrammar, booleanComponent, head, countedInteger,
    index, Option.bind_eq_bind, Option.bind_some]
  split <;> simp_all

/-- Sixty-three subscript operands fill the sixty-fourth slot with the indexed
read. Sixty-four subscript operands exhaust the budget before that prefix. -/
theorem flagElement_operand_boundary {file : OriginalFile} {ctx : ParseContext} {facts mask mode}
    {indices : Grammar file.prefixBytes IntegerOperand} {p close : Nat} {h : ArrayHead} {v : Parsed IntegerOperand}
    (head : readArrayHead file.prefixBytes (ctx.readingNames facts) ctx.arrayTable mask
      ⟨ctx.maskFirst, ctx.maskAfter⟩ mode p true = some h)
    (index : indices.read h.opened = some v) (closed : ScalarExpression.symbol file.prefixBytes v.after 41 = close)
    (present : close ≠ 0) :
    (v.value.term.readCount = 63 → (flagElement file ctx facts mask mode indices).read p =
      some (v.unary (.indexed h.item.booleanDescriptor) close)) ∧
    (v.value.term.readCount = 64 → (flagElement file ctx facts mask mode indices).read p = none) := by
  rw [flagElement_index_result head index closed present]
  constructor
  · intro count
    rw [count, ite_eq_left (by decide +kernel)]
  · intro count
    rw [count, ite_eq_right (by decide +kernel)]

theorem flagElement_original {file : OriginalFile} {ctx : ParseContext} {mask facts mode indices}
    (index : indices.Original (callerAt ctx) ExpressionActual.integer) :
    (flagElement file ctx facts mask mode indices).Original (callerAt ctx) ExpressionActual.boolean := by
  intro p result start bounded source
  refine elementsOf_original (component := booleanComponent) (embed := ExpressionActual.boolean)
    (leaf := emptyGrammar file.prefixBytes) (fun _ _ h => False.elim h) (countedInteger_original index 1) ?_ (fun _ _ _ h => h)
    start bounded source
  rintro p head ⟨ref, _, allowed, _, item⟩ idx
  rcases allowed with ⟨_, _, _, _, _, found, kind, _, _⟩
  change head.item.booleanDescriptor.initialized _ = true
  rw [item]
  exact ArrayBindings.booleanAnalysis_initialized (ArrayBindings.binding_mem (Nat.pos_of_ne_zero found)
    (ArrayBindings.lookup_bound ..)) kind _

def flagCallResult (file : OriginalFile) (p : Nat) (call : WrittenCall ReadExpression) : Parsed BooleanOperand :=
  let entry := call.entry file p .boolean ReadExpression.term
  ⟨call.args.after, ⟨.call entry.key, entry :: call.nested⟩⟩

def flagFunction (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (args : InputGrammar file.prefixBytes ReadExpression) : Grammar file.prefixBytes BooleanOperand where
  read := fun p => (readWrittenCall file.text ctx catalog mask args.read p .boolean).map (flagCallResult file p)
  At := fun p r => ∃ call, WrittenCallAt file.text ctx catalog mask args p .boolean call ∧ flagCallResult file p call = r
  recognizes := by
    intro p r bounded
    simp only [Option.map_eq_some_iff, readWrittenCall_iff (text := file.text) (g := args) bounded]
  bounds := by
    rintro p r bounded ⟨_, original, rfl⟩
    exact original.bounds bounded

noncomputable def flagGrammar (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (facts : ActiveFlow) (mode : ScalarExpression.ArrayReadMode) (args : InputGrammar file.prefixBytes ReadExpression)
    (indices : Grammar file.prefixBytes IntegerOperand) : FlagKind → Grammar file.prefixBytes BooleanOperand
  | .missing => emptyGrammar file.prefixBytes
  | .object => ordinaryFlags file.prefixBytes ctx
  | .component => flagElement file ctx facts mask mode indices
  | .function => flagFunction file ctx catalog mask args

def Grammar.selected {text : Source} (which : Nat → σ) (readers : σ → Grammar text α) : Grammar text α where
  read := fun p => (readers (which p)).read p
  At := fun p r => (readers (which p)).At p r
  recognizes := fun bounded => (readers _).recognizes bounded
  bounds := fun bounded source => (readers _).bounds bounded source

noncomputable def flagLeaves (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (facts : ActiveFlow) (mode : ScalarExpression.ArrayReadMode) (args : InputGrammar file.prefixBytes ReadExpression)
    (indices : Grammar file.prefixBytes IntegerOperand) : Grammar file.prefixBytes BooleanOperand :=
  Grammar.selected (flagKind file ctx catalog mask) (flagGrammar file ctx catalog mask facts mode args indices)

theorem flagLeaves_original {file : OriginalFile} {ctx : ParseContext} {catalog mask facts mode args indices}
    (valid : file.Valid) (inputs : InputsOriginal file (callerAt ctx) args)
    (index : indices.Original (callerAt ctx) ExpressionActual.integer) :
    (flagLeaves file ctx catalog mask facts mode args indices).Original (callerAt ctx) ExpressionActual.boolean := by
  intro p r start bounded source
  change (flagGrammar _ _ _ _ _ _ _ _ (flagKind file ctx catalog mask p)).At _ _ at source
  cases choice : flagKind file ctx catalog mask p <;> rw [choice] at source
  · contradiction
  · exact ordinaryFlags_original _ _ start bounded source
  · exact flagElement_original index start bounded source
  · obtain ⟨call, original, rfl⟩ := source
    exact original.materialize_in_unit start bounded valid
      (fun _ _ _ later limit arg => inputs (Nat.le_trans start (Nat.le_of_lt later)) limit arg)

inductive UnrefinedFlag : BooleanOperand → Prop
  | name (index : Nat) : UnrefinedFlag (.existing (.booleanName index))
  | literal (value : Bool) : UnrefinedFlag (.existing (.booleanLiteral value))
  | element (item : Boolean.ArrayDescriptor) (index : IntegerOperand) : UnrefinedFlag (.indexed item index)
  | call (key : Key) : UnrefinedFlag (.call key)

private theorem flag_shape {text ctx p c after} (source : BooleanAtomAt text ctx p c after) :
    UnrefinedFlag (.existing c) := by
  cases source
  · exact .name _
  · exact .literal _

theorem flagLeaves_shape {file : OriginalFile} {ctx catalog mask facts mode args indices p r}
    (source : (flagLeaves file ctx catalog mask facts mode args indices).At p r) : UnrefinedFlag r.value.term := by
  change (flagGrammar _ _ _ _ _ _ _ _ (flagKind file ctx catalog mask p)).At _ _ at source
  cases choice : flagKind file ctx catalog mask p <;> rw [choice] at source
  · contradiction
  · obtain ⟨cond, _, original, rfl⟩ := source
    exact flag_shape original
  · cases source with
    | leaf absent => contradiction
    | indexed => exact .element _ _
  · obtain ⟨call, _, rfl⟩ := source
    exact .call _

theorem UnrefinedFlag.branch {term : BooleanOperand} (source : UnrefinedFlag term) {caller checker flow result}
    (found : term.analyze caller checker flow = some result) : result = fun _ => flow := by
  cases source with
  | name | literal | call =>
    unfold BooleanOperand.analyze at found
    split at found <;> cases found <;> rfl
  | element =>
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp found
    split at rest <;> cases rest <;> rfl

def opaqueOutcomes (ctx : ParseContext) (model : ActiveFlow → Flow) (bodies : Bodies)
    (facts : ActiveFlow) (r : Parsed BooleanOperand) : Option (ActiveFlow × ActiveFlow) :=
  (r.value.term.analyze (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx)) r.value.entries bodies) (model facts)).map
    fun _ => (facts, facts)

noncomputable def reachedFlags (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (mode : ScalarExpression.ArrayReadMode) (args : ActiveFlow → InputGrammar file.prefixBytes ReadExpression)
    (indices : ActiveFlow → Grammar file.prefixBytes IntegerOperand) (model : ActiveFlow → Flow) (bodies : Bodies) :
    ConditionGrammar file.prefixBytes :=
  checkedRelations (fun f => flagLeaves file ctx catalog mask f mode (args f) (indices f)) (opaqueOutcomes ctx model bodies)

theorem reachedFlags_valid {file : OriginalFile} {ctx : ParseContext} {catalog mask mode args indices model bodies}
    (valid : file.Valid)
    (inputs : ∀ f, ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount f → f.path.Bounded →
      InputsOriginal file (callerAt ctx) (args f))
    (index : ∀ f, ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount f → f.path.Bounded →
      (indices f).Original (callerAt ctx) ExpressionActual.integer) :
    (reachedFlags file ctx catalog mask mode args indices model bodies).Valid ctx model bodies := by
  intro p f r start bounded compat within source
  have range := (reachedFlags file ctx catalog mask mode args indices model bodies).bounds bounded source
  obtain ⟨original, result⟩ := source
  have payload := flagLeaves_original valid (inputs f compat within) (index f compat within) start bounded original
  have common := flagLeaves_shape original
  obtain ⟨values, check, pair⟩ := Option.map_eq_some_iff.mp result
  have both := common.branch check
  cases r with
  | mk parsed yes no =>
    cases pair
    refine ⟨range.1, range.2, payload, ?_, ?_, ?_⟩
    · rw [check, both]
      apply congrArg some; funext truth; cases truth <;> rfl
    · intro truth; cases truth <;> exact compat
    · intro truth; cases truth <;> exact within

end Silver.ScalarFunctions.Occurrence.Mixed
