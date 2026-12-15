module

public import Silver.ScalarCallOriginalReading
public import Silver.ScalarCallExpressionActuals

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence
open PackageBindings

def UniqueSites (entries : List (Entry α)) : Prop := (entries.map fun entry => entry.key.site).Nodup

theorem lookup_unique_iff {entries : List (Entry α)} {key : Key} {entry : Entry α} (unique : UniqueSites entries) :
    lookup entries key = some entry ↔ entry ∈ entries ∧ entry.key = key := by
  constructor
  · intro found
    exact ⟨lookup_mem found, (lookup_iff.mp found).2⟩
  · rintro ⟨member, rfl⟩
    apply lookup_iff.mpr
    refine ⟨?_, rfl⟩
    induction entries with
    | nil => contradiction
    | cons head rest ih =>
      obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp member with rfl | later
      · have absent : rest.filter (fun e => decide (e.key.site = entry.key.site)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro e member
          simp only [decide_eq_true_eq]
          intro same
          exact fresh (List.mem_map.mpr ⟨e, member, same⟩)
        simp [absent]
      · have apart : head.key.site ≠ entry.key.site := by
          intro same
          exact fresh (List.mem_map.mpr ⟨entry, later, same.symm⟩)
        simp only [List.filter_cons, decide_eq_true_eq, apart, ↓reduceIte, ih tail later]

theorem InputsAt.separated {text : Text} {catalog callee} {g : InputGrammar text.bytes α}
    {first last ordinals position named seen inputs}
    (source : InputsAt text catalog callee g first last ordinals position named seen inputs)
    (bounded : position ≤ text.bytes.length + 1) (window : ∀ i ∈ ordinals, first ≤ i ∧ i ≤ last) :
    inputs.written.Pairwise (fun left right => left.input.after < right.selection.payloadFirst) := by
  induction source with
  | nil => exact .nil
  | @cons ordinal rest position named seen step tail stepAt later ih =>
    have thisStep := stepAt.bounds bounded (window ordinal List.mem_cons_self)
    have indices := fun i member => window i (List.mem_cons_of_mem ordinal member)
    have following := later.extents thisStep.2.2.2 indices
    exact .cons (fun arg mem => Nat.lt_of_lt_of_le thisStep.2.2.1 (following.2.2 arg mem).2.2.1)
      (ih thisStep.2.2.2 indices)

theorem ArgumentsAt.separated {text : Text} {catalog callee} {g : InputGrammar text.bytes α} {after opening args position}
    (parsed : ArgumentsAt text catalog callee g after opening args)
    (op : OpeningAt text.bytes catalog callee position after opening) (bounded : after ≤ text.bytes.length + 1) :
    args.written.Pairwise (fun left right => left.input.after < right.selection.payloadFirst) := by
  have extent := op.bounds bounded
  cases parsed with
  | bare => exact .nil
  | inputs list =>
    apply list.separated extent.2.1
    intro i inside
    obtain ⟨offset, index, rfl⟩ := List.mem_range'.mp inside
    exact ⟨by omega, by omega⟩

/-- Each operand contains the source occurrences encountered while reading
that operand, including the arguments of its nested calls. -/
structure ReadExpression where
  term : ExpressionActual
  nested : List (Entry ExpressionActual)

def ReadExpression.atom (value : ExpressionActual) : ReadExpression := ⟨value, []⟩

def ReadExpression.call (entry : Entry ExpressionActual) (children : List (Entry ExpressionActual)) : ReadExpression :=
  ⟨match entry.key.kind with
   | .integer => .integer (.call entry.key)
   | .boolean => .boolean (.call entry.key),
   entry :: children⟩

def ReadExpression.join (term : ExpressionActual) (left right : ReadExpression) : ReadExpression :=
  ⟨term, left.nested ++ right.nested⟩

def Entry.Readable (caller : Caller) (entry : Entry ExpressionActual) : Prop :=
  ∀ actual ∈ entry.written, actual.2.value.Readable caller

/-- The predicates used at the operand induction boundary refer to its
actual translated byte span. Ordinary terminals contribute no occurrences. -/
structure PayloadFacts (file : OriginalFile) (caller : Caller) (p : Nat) (parsed : ParsedInput ReadExpression) : Prop where
  term : parsed.value.term.Readable caller
  unique : UniqueSites parsed.value.nested
  readable : ∀ entry ∈ parsed.value.nested, entry.Readable caller
  inside : ∀ entry ∈ parsed.value.nested, entry.key.site.unit = file.kind ∧
    (file.site ⟨p, parsed.after⟩).span.first ≤ entry.key.site.span.first ∧
    entry.key.site.span.first < entry.key.site.span.after ∧ entry.key.site.span.after ≤ (file.site ⟨p, parsed.after⟩).span.after
  calls : ∀ key ∈ parsed.value.term.calls, ∃ entry ∈ parsed.value.nested, entry.key = key

theorem PayloadFacts.atom {file caller p after term} (ordinary : term.calls = []) (readable : term.Readable caller) :
    PayloadFacts file caller p ⟨after, ReadExpression.atom term⟩ := by
  exact ⟨readable, List.nodup_nil, by simp [ReadExpression.atom], by simp [ReadExpression.atom], by simp [ReadExpression.atom, ordinary]⟩

def WrittenCall.nested (call : WrittenCall ReadExpression) : List (Entry ExpressionActual) :=
  call.args.written.flatMap fun arg => arg.input.value.nested

def WrittenCall.materialize (call : WrittenCall ReadExpression) (file : OriginalFile) (p : Nat)
    (kind : FunctionBindings.ScalarKind) : ReadExpression :=
  ReadExpression.call (call.entry file p kind ReadExpression.term) call.nested

private theorem nested_unique {file : OriginalFile} {caller : Caller} {args : List (WrittenInput ReadExpression)}
    (facts : ∀ arg ∈ args, PayloadFacts file caller arg.selection.payloadFirst arg.input)
    (fromUnit : ∀ arg ∈ args, file.first ≤ arg.selection.payloadFirst ∧ arg.selection.payloadFirst < arg.input.after)
    (separated : args.Pairwise (fun a b => a.input.after < b.selection.payloadFirst)) :
    UniqueSites (args.flatMap fun arg => arg.input.value.nested) := by
  induction args with
  | nil => exact List.nodup_nil
  | cons arg args ih =>
    have current := facts arg List.mem_cons_self
    have start := fromUnit arg List.mem_cons_self
    obtain ⟨apart, ordered⟩ := List.pairwise_cons.mp separated
    have following := ih (fun a m => facts a (List.mem_cons_of_mem _ m))
      (fun a m => fromUnit a (List.mem_cons_of_mem _ m)) ordered
    simp only [UniqueSites, List.flatMap_cons, List.map_append, List.nodup_append]
    refine ⟨current.unique, following, ?_⟩
    intro site member other present same
    obtain ⟨left, l, rfl⟩ := List.mem_map.mp member
    obtain ⟨right, r, rfl⟩ := List.mem_map.mp present
    obtain ⟨arg', a, r⟩ := List.mem_flatMap.mp r
    have leftBounds := current.inside left l
    have rightBounds := (facts arg' (List.mem_cons_of_mem _ a)).inside right r
    have boundary := apart arg' a
    have endEq := congrArg Site.span same
    dsimp only [OriginalFile.site] at leftBounds rightBounds
    rw [endEq] at leftBounds
    omega

/-- The occurrence table depends on the actual spans and argument order,
not on the syntax used to resolve its outer head. Both ordinary and protected
heads supply these facts from their own original reader. -/
theorem WrittenCall.materialize_facts {file : OriginalFile} {caller : Caller}
    (call : WrittenCall ReadExpression) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (skipped : position ≤ Compose.skipAt file.prefixBytes position)
    (bounds : let root := call.entry file position kind ReadExpression.term
      0 < root.key.site.span.first ∧ root.key.site.span.first < root.key.site.span.after ∧
      root.key.site.span.after ≤ file.source.length + 1 ∧
      ∀ arg ∈ root.written, root.key.site.span.first < arg.2.span.first ∧
        arg.2.span.first < arg.2.span.after ∧ arg.2.span.after < root.key.site.span.after)
    (sep : call.args.written.Pairwise (fun a b => a.input.after < b.selection.payloadFirst))
    (payloads : ∀ arg ∈ call.args.written, PayloadFacts file caller arg.selection.payloadFirst arg.input) :
    PayloadFacts file caller position ⟨call.args.after, call.materialize file position kind⟩ := by
  let root := call.entry file position kind ReadExpression.term
  have rootBefore (a : WrittenInput ReadExpression) (mem : a ∈ call.args.written) :
      root.key.site.span.first < (file.site ⟨a.selection.payloadFirst, a.input.after⟩).span.first ∧
        (file.site ⟨a.selection.payloadFirst, a.input.after⟩).span.first <
          (file.site ⟨a.selection.payloadFirst, a.input.after⟩).span.after ∧
        (file.site ⟨a.selection.payloadFirst, a.input.after⟩).span.after < root.key.site.span.after :=
    bounds.2.2.2 _ (List.mem_map.mpr ⟨a, mem, rfl⟩)
  have later (entry : Entry ExpressionActual) (m : entry ∈ call.nested) :
      entry.key.site.unit = file.kind ∧ root.key.site.span.first < entry.key.site.span.first ∧
      entry.key.site.span.first < entry.key.site.span.after ∧ entry.key.site.span.after < root.key.site.span.after := by
    obtain ⟨a, present, original⟩ := List.mem_flatMap.mp m
    obtain ⟨unit, starts, progress, ends⟩ := (payloads a present).inside entry original
    have limits := rootBefore a present
    exact ⟨unit, Nat.lt_of_lt_of_le limits.1 starts, progress, Nat.lt_of_le_of_lt ends limits.2.2⟩
  have unique := nested_unique payloads (by
    intro a member
    have interior := rootBefore a member
    dsimp only [root, WrittenCall.entry, OriginalFile.site] at interior
    omega) sep
  have rootReadable : root.Readable caller := by
    intro arg mem
    obtain ⟨a, present, rfl⟩ := List.mem_map.mp mem
    exact (payloads a present).term
  have rootStart : (file.site ⟨position, call.args.after⟩).span.first ≤ root.key.site.span.first :=
    Nat.sub_le_sub_right skipped _
  change PayloadFacts file caller position ⟨call.args.after, ReadExpression.call root call.nested⟩
  constructor
  · change (match root.key.kind with | .integer => ExpressionActual.integer _ | .boolean => .boolean _).Readable caller
    cases root.key.kind <;> trivial
  · apply List.nodup_cons.mpr
    refine ⟨?_, unique⟩
    intro member
    obtain ⟨entry, present, same⟩ := List.mem_map.mp member
    have progress := (later entry present).2.1
    rw [same] at progress
    exact Nat.lt_irrefl _ progress
  · intro entry member
    rcases List.mem_cons.mp member with rfl | child
    · exact rootReadable
    · obtain ⟨a, present, origin⟩ := List.mem_flatMap.mp child
      exact (payloads a present).readable entry origin
  · intro entry member
    rcases List.mem_cons.mp member with rfl | child
    · exact ⟨rfl, rootStart, bounds.2.1, Nat.le_refl _⟩
    · obtain ⟨unit, start, progress, last⟩ := later entry child
      exact ⟨unit, Nat.le_of_lt (Nat.lt_of_le_of_lt rootStart start), progress, Nat.le_of_lt last⟩
  · intro key present
    have same : key = root.key := by
      simp only [ReadExpression.call] at present
      cases h : root.key.kind <;> simp [h, ExpressionActual.calls, IntegerOperand.calls, BooleanOperand.calls] at present <;> exact present
    exact ⟨root, List.mem_cons_self, same.symm⟩

private theorem source_facts {file : OriginalFile} {caller ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {position kind call} (source : WrittenCallAt file.text ctx catalog mask g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (payloads : ∀ arg ∈ call.args.written, PayloadFacts file caller arg.selection.payloadFirst arg.input) :
    PayloadFacts file caller position ⟨call.args.after, call.materialize file position kind⟩ := by
  have bounds := source.entry_bounds started bounded valid ReadExpression.term
  exact call.materialize_facts position kind (head_first bounded source.header.head).1
    ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.2⟩
    (source.args.separated source.header.opening (head_bounds bounded source.header.head).2) payloads

theorem WrittenCallAt.materialize {file : OriginalFile} {caller ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {position kind call} (source : WrittenCallAt file.text ctx catalog mask g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (operands : ∀ formal p value, g.At formal p value → PayloadFacts file caller p value) :
    PayloadFacts file caller position ⟨call.args.after, call.materialize file position kind⟩ :=
  source_facts source started bounded valid (fun arg member => operands _ _ _ (source.payloads arg member))

theorem WrittenCallAt.materialize_in_unit {file : OriginalFile} {caller ctx catalog mask}
    {g : InputGrammar file.prefixBytes ReadExpression} {p kind call} (source : WrittenCallAt file.text ctx catalog mask g p kind call)
    (started : file.first ≤ p) (bounded : p ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (operands : ∀ formal start value, p < start → start ≤ file.prefixBytes.length + 1 →
      g.At formal start value → PayloadFacts file caller start value) :
    PayloadFacts file caller p ⟨call.args.after, call.materialize file p kind⟩ := by
  apply source_facts source started bounded valid
  intro arg member
  have range := source.payload_range bounded member
  exact operands _ _ _ range.1 (by change arg.selection.payloadFirst ≤ file.text.bytes.length + 1; omega)
    (source.payloads arg member)

theorem WrittenCallAt.table_lookup {file : OriginalFile} {caller ctx catalog mask} {g : InputGrammar file.prefixBytes ReadExpression}
    {position kind call} (source : WrittenCallAt file.text ctx catalog mask g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1) (valid : file.Valid)
    (operands : ∀ formal p value, g.At formal p value → PayloadFacts file caller p value)
    (key : Key) (entry : Entry ExpressionActual) :
    lookup (call.materialize file position kind).nested key = some entry ↔ entry.key = key ∧
      (entry = call.entry file position kind ReadExpression.term ∨
        ∃ arg ∈ call.args.written, entry ∈ arg.input.value.nested) := by
  have built := source.materialize started bounded valid operands
  rw [lookup_unique_iff built.unique]
  simp only [WrittenCall.materialize, ReadExpression.call, WrittenCall.nested, List.mem_cons, List.mem_flatMap, and_comm]

end Silver.ScalarFunctions.Occurrence
