module

public import Silver.ScalarOutputPrefixReadScope
public import Silver.ScalarInitializerLengthRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Scope
open Predicate Compose PackageBindings Initializers

private def ParsedIn (ctx : ParseContext) (shape : α → Prop) (v : Parsed α) : Prop :=
  shape v.value.term ∧ Entries ctx v.value.entries

private def GrammarIn (ctx : ParseContext) (g : Grammar src α) (shape : α → Prop) : Prop :=
  ∀ {p v}, g.At p v → ParsedIn ctx shape v

private def InputsIn (ctx : ParseContext) (g : InputGrammar src ReadExpression) : Prop :=
  ∀ {formal p v}, g.At formal p v → Input ctx v.value

private def ConditionsIn (ctx : ParseContext) (g : ConditionGrammar src) : Prop :=
  ∀ {facts p r}, g.At facts p r → ParsedIn ctx (flag ctx) r.original

private structure ReadersIn (ctx : ParseContext) (g : ReachedReaders src) : Prop where
  integers : ∀ mode facts, GrammarIn ctx (g.integer mode facts) (integer ctx)
  conditions : ∀ mode, ConditionsIn ctx (g.condition mode)

private theorem noEntries : Entries ctx [] := by simp [Entries]

private theorem appendEntries (left : Entries ctx a) (right : Entries ctx b) : Entries ctx (a ++ b) := by
  intro e member
  rcases List.mem_append.mp member with h | h
  · exact left e h
  · exact right e h

private theorem callEntries {file : OriginalFile} {ctx catalog mask p kind call}
    {g : InputGrammar file.prefixBytes ReadExpression} (source : WrittenCallAt file.text ctx catalog mask g p kind call)
    (inputs : InputsIn ctx g) : Entries ctx (call.entry file p kind ReadExpression.term :: call.nested) := by
  have args (a : WrittenInput ReadExpression) (member : a ∈ call.args.written) : Input ctx a.input.value :=
    inputs (source.payloads a member)
  intro entry member a written
  rcases List.mem_cons.mp member with rfl | nested
  · obtain ⟨arg, belongs, rfl⟩ := List.mem_map.mp written
    exact (args arg belongs).1
  · obtain ⟨arg, belongs, child⟩ := List.mem_flatMap.mp nested
    exact (args arg belongs).2 entry child a written

private theorem chainIn {ctx : ParseContext} {tokens : OperatorGrammar src σ} {first next : Grammar src α}
    {op : σ → α → α → α} {shape : α → Prop} (head : GrammarIn ctx first shape) (rest : GrammarIn ctx next shape)
    (combine : ∀ k a b, shape a → shape b → shape (op k a b)) : GrammarIn ctx (chain tokens first next op) shape := by
  rintro p result ⟨initial, parsed, tail⟩
  have shaped := head parsed
  clear parsed
  induction tail with
  | stop => exact shaped
  | next _ child _ ih =>
    have right := rest child
    exact ih ⟨combine _ _ _ shaped.1 right.1, appendEntries shaped.2 right.2⟩

private theorem integerGrammar {g : Grammar src IntegerOperand} (head : GrammarIn ctx g (integer ctx)) :
    GrammarIn ctx (integers g sign) (integer ctx) := by
  have factor : GrammarIn ctx (factors g) (integer ctx) := by
    intro p v source
    cases source with
    | primary _ parse | absolute _ parse => exact ⟨(head parse).1, (head parse).2⟩
  have binary (op : BinaryOperator) (a b) (x : integer ctx a) (y : integer ctx b) :
      integer ctx (.binary op a b) := ⟨x, y⟩
  have term : GrammarIn ctx (terms g) (integer ctx) := chainIn factor factor binary
  have signed : GrammarIn ctx (signedTerms (terms g) sign) (integer ctx) := by
    intro p v source
    cases source with
    | ordinary _ _ _ parse | signed _ _ _ _ parse => exact ⟨(term parse).1, (term parse).2⟩
    | minimum => exact ⟨trivial, noEntries⟩
  intro p v parsed
  exact chainIn (tokens := integerOperators src .adding) signed term binary parsed

private theorem integerBase (item : ArrayBindings.Binding) : ArrayBindings.scalarLimit < item.viewDescriptor.base := by
  by_cases stored : item.viewSlot = 0 <;>
    simp only [ArrayBindings.Binding.viewDescriptor, stored, ↓reduceIte, ArrayBindings.Binding.descriptor] <;> omega

private theorem primariesIn {file : OriginalFile} {ctx catalog mask selectCall kind}
    {child : InputGrammar file.prefixBytes ReadExpression} {leaf : Grammar file.prefixBytes (ScalarTerm kind)}
    (base : GrammarIn ctx leaf (fun t => actual ctx (embedScalar kind t))) (args : InputsIn ctx child) :
    GrammarIn ctx (primaries file ctx catalog mask selectCall child kind leaf) (fun t => actual ctx (embedScalar kind t)) := by
  intro p v source
  cases source with
  | leaf _ parsed => exact base parsed
  | call _ written =>
    refine ⟨?_, callEntries written args⟩
    cases kind <;> trivial

private theorem integerLevelIn {file : OriginalFile} {ctx catalog mask} {previous : Readers file.prefixBytes}
    (inputs : ∀ mode, InputsIn ctx (previous.input mode))
    (prior : ∀ mode, GrammarIn ctx (previous.integer mode) (integer ctx)) (mode) :
    GrammarIn ctx (integerLevel file ctx catalog mask ctx.scalarNames previous mode) (integer ctx) := by
  apply integerGrammar
  intro p v grouped
  cases grouped with
  | grouped _ child _ => exact ⟨(prior mode child).1, (prior mode child).2⟩
  | atom _ primary =>
    apply primariesIn (kind := .integer) (args := inputs mode) _ primary
    intro q r component
    cases component with
    | indexed _ _ subscript _ =>
      have index := prior .noElements subscript
      exact ⟨⟨integerBase _, index.1⟩, index.2⟩
    | leaf parse =>
      cases parse.2 with
      | shape => exact ⟨trivial, noEntries⟩
      | ordinary atom =>
        cases atom with
        | unsigned | signed => exact ⟨trivial, noEntries⟩
        | name _ _ _ _ _ found _ _ =>
          exact ⟨found ▸ ScalarExpression.lookup_bound _ _ _ _ _ _, noEntries⟩

private theorem flagAtom {src ctx p c after} (atom : BooleanAtomAt src ctx p c after) : flag ctx (.existing c) := by
  cases atom with
  | @name ref _ _ => exact BooleanBindings.lookup_bound src ctx.booleanNames ref.first ref.after ref.qualifierFirst ref.qualifierAfter
  | literal => trivial

private theorem flagsIn {file : OriginalFile} {ctx catalog mask facts mode args indices}
    (inputs : InputsIn ctx args) (subscripts : GrammarIn ctx indices (integer ctx)) :
    GrammarIn ctx (flagLeaves file ctx catalog mask facts mode args indices) (flag ctx) := by
  intro p r source
  change (flagGrammar _ _ _ _ _ _ _ _ (flagKind file ctx catalog mask p)).At _ _ at source
  cases choice : flagKind file ctx catalog mask p <;> rw [choice] at source
  · contradiction
  · obtain ⟨_, _, atom, rfl⟩ := source
    exact ⟨flagAtom atom, noEntries⟩
  · cases source with
    | leaf parse => contradiction
    | indexed _ _ subscript _ =>
      have index := subscripts subscript.1
      exact ⟨⟨by dsimp [ArrayBindings.Binding.booleanDescriptor]; omega, index.1⟩, index.2⟩
  · obtain ⟨call, original, rfl⟩ := source
    exact ⟨trivial, callEntries original inputs⟩

private theorem reachedInputsIn {file : OriginalFile} {ctx mask facts model bodies ints conds}
    (int : GrammarIn ctx ints (integer ctx)) (bool : ConditionsIn ctx conds) :
    InputsIn ctx (reachedInputs file ctx mask facts model bodies ints conds) := by
  intro formal p r source
  cases source with
  | array => exact ⟨integerBase _, noEntries⟩
  | boolean _ _ _ original => exact bool original
  | integer _ _ _ original _ _ _ => exact int original

private theorem groupedIn {base nested : ConditionGrammar src}
    (leaf : ConditionsIn ctx base) (child : ConditionsIn ctx nested) : ConditionsIn ctx (conditionGroups base nested) := by
  intro facts p r source
  cases source with
  | atom _ read => exact leaf read
  | group _ read _ => exact ⟨(child read).1, (child read).2⟩

private theorem factorsIn {g : ConditionGrammar src} (shape : ConditionsIn ctx g) : ConditionsIn ctx (conditionFactors g) := by
  intro facts p r source
  cases source with
  | primary _ read | negated _ read => exact ⟨(shape read).1, (shape read).2⟩

private theorem comparisonsIn {g : ConditionGrammar src} (shape : ConditionsIn ctx g) : ConditionsIn ctx (conditionComparisons g) := by
  intro facts p r source
  cases source with
  | single read _ => exact shape read
  | compared l _ _ r => exact ⟨⟨(shape l).1, (shape r).1⟩, appendEntries (shape l).2 (shape r).2⟩

private theorem tailIn {g : ConditionGrammar src} (shape : ConditionsIn ctx g)
    {start facts previous left result} (tail : ReachedTailAt (text := src) g.At start facts previous left result)
    (first : ParsedIn ctx (flag ctx) left.original) : ParsedIn ctx (flag ctx) result.original := by
  induction tail with
  | stop => exact first
  | @next previous left next op right final token permitted child allowed tail ih =>
    have second := shape child
    apply ih
    refine ⟨?_, appendEntries first.2 second.2⟩
    cases op <;> exact ⟨first.1, second.1⟩

private theorem chainConditions {g : ConditionGrammar src} (shape : ConditionsIn ctx g) : ConditionsIn ctx (conditionChain g) := by
  rintro facts p r ⟨head, parsed, tail⟩
  exact tailIn shape tail (shape parsed)

private theorem integerRelations {g : Grammar src IntegerOperand} (ints : GrammarIn ctx g (integer ctx)) :
    GrammarIn ctx (relations g integerRelation) (flag ctx) := by
  intro p r source
  cases source with
  | single _ _ impossible => contradiction
  | compared l _ selected r =>
    cases selected
    exact ⟨⟨(ints l).1, (ints r).1⟩, appendEntries (ints l).2 (ints r).2⟩

private theorem level {file : OriginalFile} {ctx catalog mask model bodies lengths} {previous : ReachedReaders file.prefixBytes}
    (pureFrame : ctx.pure = true) (lengthsIn : ConditionsIn ctx lengths) (prior : ReadersIn ctx previous) :
    ReadersIn ctx (reachedLevel file ctx catalog mask model bodies lengths previous) := by
  let args := fun facts => previous.atFlow ctx mask model bodies facts
  have argsIn (facts mode) : InputsIn ctx ((args facts).input mode) :=
    reachedInputsIn (prior.integers mode facts) (prior.conditions mode)
  let ints := fun mode facts => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args facts) mode)
  have intsIn (mode facts) : GrammarIn ctx (ints mode facts) (integer ctx) :=
    fun read => integerLevelIn (argsIn facts) (fun m => prior.integers m facts) mode read.1
  refine ⟨intsIn, ?_⟩
  intro mode
  apply chainConditions
  intro facts p r source
  let leaves := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode) (previous.integer .noElements) model bodies
  have leafIn : ConditionsIn ctx leaves := fun read => flagsIn (argsIn _ mode) (prior.integers .noElements _) read.1
  have fallback : ConditionsIn ctx (leaves.fallback (validityPrimary file.prefixBytes ctx mask)) := by
    rintro facts p r (read | ⟨_, valid⟩)
    · exact leafIn read
    · obtain ⟨_, _, _, rfl⟩ := valid
      exact ⟨trivial, noEntries⟩
  have primary : ConditionsIn ctx (conditionGroups (leaves.fallback (validityPrimary file.prefixBytes ctx mask))
      (previous.condition mode)) := groupedIn fallback (prior.conditions mode)
  cases choice : relationKind file ctx catalog mask p
  all_goals simp only [ConditionGrammar.selected, choice] at source
  · exact comparisonsIn (factorsIn primary) source
  · exact integerRelations (intsIn mode facts) source.1
  · have impossible := pureFrame.symm.trans source.1
    contradiction
  · have impossible := pureFrame.symm.trans source.1
    contradiction
  · exact lengthsIn source

/-- Every value and original written argument comes from the finite physical
reader. A component or whole-array formal can inspect only its descriptor cells. -/
theorem readInput_in {file ctx catalog facts bodies formal p v}
    (pureFrame : ctx.pure = true) (bound : p ≤ file.prefixBytes.length + 1)
    (read : NativeInput.readAt file ctx catalog NativeInput.ordinary facts (fun f => ctx.flow f) bodies
      (initializerLengths file.prefixBytes ctx) formal p = some v) : Input ctx v.value := by
  let lengths := initializerLengths file.prefixBytes ctx
  have lengthIn : ConditionsIn ctx lengths := by
    rintro _ _ _ ⟨_, _, _, _, _⟩
    exact ⟨trivial, noEntries⟩
  have depth (n : Nat) : ReadersIn ctx (reachedDepth file ctx catalog NativeInput.ordinary.mask
      (fun f => ctx.flow f) bodies lengths n) := by
    induction n with
    | zero => exact ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩
    | succ n ih => exact level pureFrame lengthIn ih
  let readers := reachedSource file ctx catalog NativeInput.ordinary.mask (fun f => ctx.flow f) bodies lengths
  have sourceReads : ReadersIn ctx readers := depth (file.prefixBytes.length + 2)
  change readReachedInput file ctx NativeInput.ordinary.mask facts (fun f => ctx.flow f) bodies
    (readers.integer NativeInput.ordinary.mode facts) (readers.condition NativeInput.ordinary.mode) formal p = some v at read
  have parsed := (readReachedInput_iff bound).mp read
  exact reachedInputsIn (sourceReads.integers _ _) (sourceReads.conditions _) parsed

end Silver.ScalarFunctions.Occurrence.Mixed.OutputPrefix.Scope
