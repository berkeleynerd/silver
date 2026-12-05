module

public import Silver.ScalarCallReachedReaders

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate PackageBindings
open ScalarExpression (ArrayReadMode)

/-- The source result, complete occurrence table and physical branch flows all
survive replacement of the child readers at or beyond this cursor. -/
def ConditionGrammar.IncludesFrom {text : Source} (a b : ConditionGrammar text) (lower : Nat) : Prop :=
  ∀ {facts p r}, lower ≤ p → p ≤ text.length + 1 → a.At facts p r → b.At facts p r

structure ReachedReaders.IncludesFrom {text : Source} (a b : ReachedReaders text) (lower : Nat) : Prop where
  integer : ∀ mode f, (a.integer mode f).IncludesFrom (b.integer mode f) lower
  condition : ∀ mode, (a.condition mode).IncludesFrom (b.condition mode) lower

theorem ReachedReaders.IncludesFrom.atFlow {file : OriginalFile} {a b : ReachedReaders file.prefixBytes} {lower}
    (inc : a.IncludesFrom b lower) (ctx mask model bodies facts) :
    (a.atFlow ctx mask model bodies facts).IncludesFrom (b.atFlow ctx mask model bodies facts) lower := by
  refine ⟨?_, fun mode => inc.integer mode facts⟩
  intro mode formal p v started bounded source
  cases source with
  | array nz visible original => exact .array nz visible original
  | boolean nz scalar kind original => exact .boolean nz scalar kind (inc.condition mode started bounded original)
  | integer nz scalar kind original inferred nonempty fits =>
    exact .integer nz scalar kind (inc.integer mode facts started bounded original) inferred nonempty fits

private theorem flags_include {file : OriginalFile} {ctx catalog mask mode facts args args' indices indices' lower}
    (inputs : InputsIncludeFrom args args' (lower + 1)) (subs : indices.IncludesFrom indices' (lower + 1)) :
    (flagLeaves file ctx catalog mask facts mode args indices).IncludesFrom
      (flagLeaves file ctx catalog mask facts mode args' indices') lower := by
  intro p r first bounded source
  change (flagGrammar _ _ _ _ _ _ _ _ (flagKind file ctx catalog mask p)).At _ _ at source ⊢
  cases selected : flagKind file ctx catalog mask p <;> rw [selected] at source
  · exact source
  · exact source
  · exact elementsOf_include (component := booleanComponent) (countedInteger_include subs 1) first bounded source
  · obtain ⟨call, original, rfl⟩ := source
    refine ⟨call, original.with_payloads ?_, rfl⟩
    intro arg member
    have range := original.payload_range bounded member
    apply inputs _ _ (original.payloads arg member)
    · omega
    · change arg.selection.payloadFirst ≤ file.text.bytes.length + 1
      omega

private theorem groups_include_at {text : Source} {a b nested nested' : ConditionGrammar text} {lower}
    (leaves : a.IncludesFrom b lower) (inside : nested.IncludesFrom nested' (lower + 1)) :
    (conditionGroups a nested).IncludesFrom (conditionGroups b nested') lower := by
  intro f p r first bounded source
  cases source with
  | atom absent child => exact .atom absent (leaves first bounded child)
  | group op child cl =>
    have extent := symbol_extent bounded op
    exact .group op (inside (by omega) extent.2 child) cl

private theorem factors_include_at {text : Source} {a b : ConditionGrammar text} {lower} (inc : a.IncludesFrom b lower) :
    (conditionFactors a).IncludesFrom (conditionFactors b) lower := by
  intro f p r first bounded source
  cases source with
  | primary absent child => exact .primary absent (inc first bounded child)
  | negated token child =>
    have extent := (notToken text).bounds bounded token
    exact .negated token (inc (by omega) extent.2 child)

private theorem comparisons_include_at {text : Source} {a b : ConditionGrammar text} {lower} (inc : a.IncludesFrom b lower) :
    (conditionComparisons a).IncludesFrom (conditionComparisons b) lower := by
  intro f p r first bounded source
  cases source with
  | single child absent => exact .single (inc first bounded child) absent
  | compared left token kind right =>
    have extent := a.bounds bounded left
    have after := (comparisons text).bounds extent.2 token
    exact .compared (inc first bounded left) token kind (inc (by omega) after.2 right)

private theorem ReachedTailAt.replaceFrom {text : Source} {a b : ConditionGrammar text}
    {lower start f previous left result} (inc : a.IncludesFrom b lower)
    (tail : ReachedTailAt (text := text) a.At start f previous left result)
    (begins : lower ≤ left.original.after) (bounded : left.original.after ≤ text.length + 1) :
    ReachedTailAt (text := text) b.At start f previous left result := by
  induction tail with
  | stop absent => exact .stop absent
  | next token permitted child allowed later ih =>
    have gap := (logical text).bounds bounded token
    have extent := a.bounds gap.2 child
    exact .next token permitted (inc (by omega) gap.2 child) allowed
      (ih (Nat.le_trans begins (Nat.le_of_lt (Nat.lt_trans gap.1 extent.1))) extent.2)

private theorem chain_include_at {text : Source} {a b : ConditionGrammar text} {lower} (inc : a.IncludesFrom b lower) :
    (conditionChain a).IncludesFrom (conditionChain b) lower := by
  rintro f p r first bounded ⟨head, original, tail⟩
  have extent := a.bounds bounded original
  exact ⟨head, inc first bounded original, tail.replaceFrom inc (by omega) extent.2⟩

/-- The predefined-call fallback observes failure of a competing parse. Equal
child readings in both directions preserve that negative source premise. -/
theorem reachedLevel_include {file : OriginalFile} {ctx catalog mask model bodies lengths}
    {a b : ReachedReaders file.prefixBytes} {lower}
    (forward : a.IncludesFrom b (lower + 1)) (backward : b.IncludesFrom a (lower + 1)) :
    (reachedLevel file ctx catalog mask model bodies lengths a).IncludesFrom
      (reachedLevel file ctx catalog mask model bodies lengths b) lower := by
  let ints := fun (r : ReachedReaders file.prefixBytes) mode f => countedInteger
    (integerLevel file ctx catalog mask ctx.scalarNames (r.atFlow ctx mask model bodies f) mode)
  have integer (mode f) : (ints a mode f).IncludesFrom (ints b mode f) lower :=
    countedInteger_include (integerLevel_include (forward.atFlow ctx mask model bodies f))
  refine ⟨integer, ?_⟩
  intro mode
  apply chain_include_at
  intro f p r first bounded original
  let leaf := fun (x : ReachedReaders file.prefixBytes) => reachedFlags file ctx catalog mask mode
    (fun g => (x.atFlow ctx mask model bodies g).input mode) (x.integer .noElements) model bodies
  have leaves {x y : ReachedReaders file.prefixBytes} (inc : x.IncludesFrom y (lower + 1)) :
      (leaf x).IncludesFrom (leaf y) lower := by
    intro g q v start bound read
    exact ⟨flags_include ((inc.atFlow ctx mask model bodies g).1 mode) (inc.integer .noElements g) start bound read.1, read.2⟩
  let primary := fun (x : ReachedReaders file.prefixBytes) =>
    conditionGroups ((leaf x).fallback (validityPrimary file.prefixBytes ctx mask)) (x.condition mode)
  have primaries : (primary a).IncludesFrom (primary b) lower := by
    intro g q v start bound read
    apply groups_include_at (a := (leaf a).fallback (validityPrimary file.prefixBytes ctx mask))
      (b := (leaf b).fallback (validityPrimary file.prefixBytes ctx mask)) _ (forward.condition mode) start bound read
    intro g q v start bound read
    rcases read with good | ⟨absent, predefined⟩
    · exact Or.inl (leaves forward start bound good)
    · exact Or.inr ⟨fun ⟨other, seen⟩ => absent ⟨other, leaves backward start bound seen⟩, predefined⟩
  cases choice : relationKind file ctx catalog mask p
  all_goals simp only [ConditionGrammar.selected, choice] at original ⊢
  · exact comparisons_include_at (factors_include_at primaries) first bounded original
  · exact ⟨relations_include (integer mode f) first bounded original.1, original.2⟩
  · exact ⟨original.1, originalTextRelations_include (fun later => integer mode f (Nat.le_trans (Nat.le_succ _) later))
      first bounded original.2.1, original.2.2⟩
  · exact ⟨original.1, originalTextRelations_include (fun later => integer mode f (Nat.le_trans (Nat.le_succ _) later))
      first bounded original.2.1, original.2.2⟩
  · exact original

/-- Once both depth budgets exceed the remaining source span, every reading
and rejection is stable, including negative fallback tests and branch flow. -/
theorem reachedDepth_stable {file : OriginalFile} {ctx catalog mask model bodies lengths}
    (n m lower : Nat) (enough : file.prefixBytes.length + 1 - lower < n)
    (also : file.prefixBytes.length + 1 - lower < m) :
    (reachedDepth file ctx catalog mask model bodies lengths n).IncludesFrom
      (reachedDepth file ctx catalog mask model bodies lengths m) lower ∧
    (reachedDepth file ctx catalog mask model bodies lengths m).IncludesFrom
      (reachedDepth file ctx catalog mask model bodies lengths n) lower := by
  induction n generalizing m lower with
  | zero => omega
  | succ n ih =>
    by_cases endOfFile : file.prefixBytes.length + 1 ≤ lower
    · have empty (x y : ReachedReaders file.prefixBytes) : x.IncludesFrom y lower := by
        constructor
        · intro mode f p v start bound read
          have limits := (x.integer mode f).bounds bound read
          omega
        · intro mode f p r start bound read
          have limits := (x.condition mode).bounds bound read
          omega
      exact ⟨empty .., empty ..⟩
    · cases m with
      | zero => omega
      | succ m =>
        obtain ⟨one, two⟩ := ih m (lower + 1) (by omega) (by omega)
        exact ⟨reachedLevel_include one two, reachedLevel_include two one⟩

noncomputable def reachedSource (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (model : ActiveFlow → Flow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) :
    ReachedReaders file.prefixBytes := reachedDepth file ctx catalog mask model bodies lengths (file.prefixBytes.length + 2)

/-- Unfolding one grammar level over the complete reader gives the same typed
readings on every source cursor. The result retains the original child spans. -/
theorem reachedSource_unfold {file : OriginalFile} {ctx catalog mask model bodies lengths} :
    let r := reachedSource file ctx catalog mask model bodies lengths
    r.IncludesFrom (reachedLevel file ctx catalog mask model bodies lengths r) 0 ∧
      (reachedLevel file ctx catalog mask model bodies lengths r).IncludesFrom r 0 := by
  exact reachedDepth_stable (file.prefixBytes.length + 2) (file.prefixBytes.length + 2 + 1) 0 (by omega) (by omega)

end Silver.ScalarFunctions.Occurrence.Mixed
