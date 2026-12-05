module

public import Silver.ScalarInitializerPayloadSites

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Compose Predicate Initializers PackageBindings

abbrev ConditionEntries (P : Entry ExpressionActual → Prop) (g : ConditionGrammar text) :=
  ∀ {facts p r}, p ≤ text.length + 1 → g.At facts p r → EntriesAt P r.original.value.entries

private theorem booleanEntries {P} {leaf child : ConditionGrammar text} (base : ConditionEntries P leaf)
    (inner : ConditionEntries P child) : ConditionEntries P (conditionComparisons (conditionFactors (conditionGroups leaf child))) := by
  let groups := conditionGroups leaf child
  have grouped : ConditionEntries P groups := by
    intro facts p r b written
    cases written with
    | atom _ found => exact base b found
    | group opened found _ => have nested := inner (symbol_extent b opened).2 found; exact nested
  have factor : ConditionEntries P (conditionFactors groups) := by
    intro facts p r b written
    cases written with
    | primary _ found => exact grouped b found
    | negated token found => have nested := grouped ((notToken text).bounds b token).2 found; exact nested
  intro facts p r b written
  cases written with
  | single lhs _ => exact factor b lhs
  | compared lhs mark _ rhs =>
    have gap := (comparisons text).bounds ((conditionFactors groups).bounds b lhs).2 mark
    exact (factor b lhs).append (factor gap.2 rhs)

private theorem reachedChainEntries {P} {g : ConditionGrammar text} (parts : ConditionEntries P g) :
    ConditionEntries P (conditionChain g) := by
  rintro facts p r bound ⟨head, found, tail⟩
  have left := parts bound found
  have inside := (g.bounds bound found).2
  clear found
  generalize (none : Option ChainKind) = previous at tail
  induction tail with
  | stop => exact left
  | @next _ l _ op r _ token _ child _ _ ih =>
    have gap := (logical text).bounds inside token
    exact ih (left.append (parts gap.2 child)) (g.bounds gap.2 child).2

private theorem textEntries {P} {ctx : ParseContext} {g : Grammar text IntegerOperand}
    (ints : EntryGrammar P g) (kind) : EntryGrammar P (originalTextRelations ctx g kind) := by
  let grammar := textGrammar ctx g kind
  have operand {p value} (bound : p ≤ text.length + 1) (written : grammar.At p value) : EntriesAt P value.value.entries := by
    have stored := textGrammar_original bound ((grammar.recognizes bound).mpr written)
    have parts := stored.source.parts bound
    rw [stored.entries]
    intro e member
    obtain ⟨c, present, found⟩ := List.mem_flatMap.mp member
    obtain ⟨_, advances, limit, parsed⟩ := parts.source c present
    exact ints (Nat.le_trans (Nat.le_of_lt advances) (Nat.le_trans limit parts.extent.2)) parsed e found
  intro p r bound written
  cases written with
  | compared lhs mark _ rhs _ =>
    have gap := (comparisons text).bounds (grammar.bounds bound lhs).2 mark
    exact (operand bound lhs).append (operand gap.2 rhs)

private theorem scalarEntries {P} {g : Grammar text IntegerOperand} (ints : EntryGrammar P g) :
    EntryGrammar P (relations g integerRelation) := by
  intro p r b written
  cases written with
  | single lhs _ _ => have parts := ints b lhs; exact parts
  | compared lhs mark _ rhs =>
    have gap := (comparisons text).bounds (g.bounds b lhs).2 mark
    exact (ints b lhs).append (ints gap.2 rhs)

private theorem flagEntries {P} {file : OriginalFile} {ctx : ParseContext} {catalog mask facts mode args idx}
    (inputs : InputArguments P args) (index : EntryGrammar (WrittenArguments P) idx) :
    EntryGrammar (WrittenArguments P) (flagLeaves file ctx catalog mask facts mode args idx) := by
  intro p r bound written
  change (flagGrammar file ctx catalog mask facts mode args idx (flagKind file ctx catalog mask p)).At p r at written
  cases kind : flagKind file ctx catalog mask p <;> rw [kind] at written
  · contradiction
  · obtain ⟨_, _, _, rfl⟩ := written; intro e member; cases member
  · apply elementEntries (component := booleanComponent) (indices := countedInteger idx 1) _ (fun b h => index b h.1) bound written
    intro _ _ _ absent; contradiction
  · obtain ⟨call, source, rfl⟩ := written
    exact headerCallEntries inputs bound source

/-- Every occurrence table in an initializer reader comes from its original
arguments. This covers calls in indices, Images, slice endpoints and in
both branches of nested Boolean expressions with distinct reached flows. -/
theorem depthEntries {P : ExpressionActual → Prop} (file : OriginalFile) (ctx : ParseContext) (catalog mask model bodies) (depth : Nat)
    (integers : ∀ t, P (.integer t)) (arrays : ∀ id d, P (.array id d))
    (booleans : ∀ t, HeaderConditionSites file.prefixBytes ctx t → P (.boolean t)) :
    let readers := reachedDepth file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx) depth
    (∀ mode f, EntryGrammar (WrittenArguments P) (readers.integer mode f)) ∧
    (∀ mode, ConditionEntries (WrittenArguments P) (readers.condition mode)) := by
  induction depth with
  | zero => exact ⟨fun _ _ {_ _} _ absent => False.elim absent, fun _ {_ _ _} _ absent => False.elim absent⟩
  | succ n prior =>
    let lengths := initializerLengths file.prefixBytes ctx
    let old := reachedDepth file ctx catalog mask model bodies lengths n
    let args := fun f => old.atFlow ctx mask model bodies f
    have inputs f mode : InputArguments P ((args f).input mode) := by
      intro formal p actual b reading
      cases reading with
      | array => exact ⟨arrays _ _, fun _ absent => by cases absent⟩
      | boolean _ _ _ found =>
        exact ⟨booleans _ (reachedDepthHeaderSites n mode found), prior.2 mode b found⟩
      | integer _ _ _ found _ _ _ => exact ⟨integers _, prior.1 mode f b found⟩
    let ints := fun mode f => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args f) mode)
    have integer mode f : EntryGrammar (WrittenArguments P) (ints mode f) := by
      intro p r b h
      exact integerLevelEntries (inputs f) (fun mode => prior.1 mode f) mode b h.1
    refine ⟨integer, ?_⟩
    intro mode
    let leaf := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode) (old.integer .noElements) model bodies
    have prim : ConditionEntries (WrittenArguments P) (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) := by
      intro f p r b written
      rcases written with selected | ⟨_, _, _, _, rfl⟩
      · exact flagEntries (inputs f mode) (prior.1 .noElements f) b selected.1
      · intro e absent; cases absent
    apply reachedChainEntries
    intro f p r b written
    let options := fun kind => match kind with
      | RelationKind.boolean => conditionComparisons (conditionFactors (conditionGroups (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) (old.condition mode)))
      | .integer => reachedScalar ctx (ints mode) model bodies
      | .string => reachedText ctx (ints mode) .string model bodies
      | .character => reachedText ctx (ints mode) .character model bodies
      | .length => lengths
    have branch (kind) : ConditionEntries (WrittenArguments P) (options kind) := by
      cases kind with
      | boolean => exact booleanEntries prim (prior.2 mode)
      | integer => exact fun {f _ _} b h => scalarEntries (integer mode f) b h.1
      | string | character => exact fun {f _ _} b h => textEntries (integer mode f) _ b h.2.1
      | length => intro _ _ _ _ h; cases h; intro e absent; cases absent
    exact branch (relationKind file ctx catalog mask p) b written

theorem reachedIntegerEntries {file : OriginalFile} {ctx catalog mask model bodies} (mode f) :
    EntryGrammar (HeaderEntry file.prefixBytes ctx.names)
      ((reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)).integer mode f) :=
  (depthEntries file ctx catalog mask model bodies (file.prefixBytes.length + 2) (fun _ => trivial) (fun _ _ => trivial)
    (fun _ sites => ⟨ctx, rfl, sites⟩)).1 mode f

theorem reachedConditionEntries {file : OriginalFile} {ctx catalog mask model bodies} (mode) :
    ConditionEntries (HeaderEntry file.prefixBytes ctx.names)
      ((reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)).condition mode) :=
  (depthEntries file ctx catalog mask model bodies (file.prefixBytes.length + 2) (fun _ => trivial) (fun _ _ => trivial)
    (fun _ sites => ⟨ctx, rfl, sites⟩)).2 mode

end Silver.ScalarFunctions.Occurrence.Mixed
