module

public import Silver.ScalarInitializerHeaderConditionSites

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Compose Predicate Initializers PackageBindings
open ScalarExpression (skip_bounds)

/-- A Boolean call actual carries its original reached condition in the
initializer's name environment even when the enclosing operand is Integer. -/
def HeaderArgument (text : Source) (names : Bindings.BindingEnvironment) : ExpressionActual → Prop
  | .boolean term => ∃ ctx : ParseContext, ctx.names = names ∧ HeaderConditionSites text ctx term
  | .integer _ | .array .. => True

def WrittenArguments (P : ExpressionActual → Prop) (e : Entry ExpressionActual) : Prop :=
  ∀ arg ∈ e.written, P arg.2.value

abbrev HeaderEntry (text : Source) (names : Bindings.BindingEnvironment) := WrittenArguments (HeaderArgument text names)

abbrev EntriesAt (P : Entry ExpressionActual → Prop) (entries : List (Entry ExpressionActual)) := ∀ e ∈ entries, P e

theorem EntriesAt.append {P a b} (one : EntriesAt P a) (two : EntriesAt P b) : EntriesAt P (a ++ b) :=
  fun e found => (List.mem_append.mp found).elim (one e) (two e)

abbrev EntryGrammar (P : Entry ExpressionActual → Prop) (g : Grammar text α) :=
  ∀ {p r}, p ≤ text.length + 1 → g.At p r → EntriesAt P r.value.entries

abbrev InputArguments (P : ExpressionActual → Prop) (g : InputGrammar text ReadExpression) : Prop :=
  ∀ {f p r}, p ≤ text.length + 1 → g.At f p r →
    P r.value.term ∧ EntriesAt (WrittenArguments P) r.value.nested

theorem headerCallEntries {P} {file : OriginalFile} {ctx catalog mask} {args : InputGrammar file.prefixBytes ReadExpression} {p kind call}
    (inputs : InputArguments P args) (bound : p ≤ file.prefixBytes.length + 1)
    (source : WrittenCallAt file.text ctx catalog mask args p kind call) :
    EntriesAt (WrittenArguments P) (call.entry file p kind ReadExpression.term :: call.nested) := by
  have arguments (arg) (listed : arg ∈ call.args.written) := inputs
    (by have h := source.payload_range bound listed; change arg.selection.payloadFirst ≤ file.text.bytes.length + 1; omega) (source.payloads arg listed)
  intro e member
  rcases List.mem_cons.mp member with rfl | nested
  · intro arg included
    obtain ⟨written, found, rfl⟩ := List.mem_map.mp included
    exact (arguments written found).1
  · obtain ⟨written, listed, found⟩ := List.mem_flatMap.mp nested
    exact (arguments written listed).2 e found

private theorem chainEntries {P} {ops : OperatorGrammar text σ} {first next : Grammar text α} {make}
    (left : EntryGrammar P first) (right : EntryGrammar P next) : EntryGrammar P (chain ops first next make) := by
  rintro p r bound ⟨head, written, tail⟩
  have initial := left bound written
  have bounded := (first.bounds bound written).2
  clear written
  induction tail with
  | stop => exact initial
  | next token child _ ih =>
    have gap := (ops.bounds bounded token).2
    exact ih (initial.append (right gap child)) (next.bounds gap child).2

private theorem integerEntries {P} {primary : Grammar text IntegerOperand} (leaf : EntryGrammar P primary) (sign) :
    EntryGrammar P (integers primary sign) := by
  have factorsAt : EntryGrammar P (factors primary) := by
    intro p r b stage
    cases stage with
    | primary _ written => exact leaf b written
    | absolute keyword written => have children := leaf keyword.bounds.2 written; exact children
  have termsAt : EntryGrammar P (terms primary) := chainEntries factorsAt factorsAt
  have signedAt : EntryGrammar P (signedTerms (terms primary) sign) := by
    intro p r b stage
    cases stage with
    | ordinary _ _ _ written => exact termsAt (skip_bounds text p b).2 written
    | minimum => intro e member; cases member
    | signed _ inside _ _ written =>
      have inner := termsAt (skip_bounds text _ (by omega)).2 written
      exact inner
  intro p r b h
  exact chainEntries (ops := integerOperators text .adding) (make := IntegerOperand.binary) signedAt termsAt b h

theorem elementEntries {P} {component : Component α} {names arrays mask contextMask mode} {leaf : Grammar text α} {indices}
    (heads : EntryGrammar P leaf) (subscripts : EntryGrammar P indices) :
    EntryGrammar P (elementsOf component names arrays mask contextMask mode leaf indices) := by
  intro _ _ b source
  cases source with
  | leaf read => exact heads b read
  | indexed _ head idx _ => exact subscripts (head.extent b).2 idx

private theorem primaryEntries {P} {file : OriginalFile} {ctx catalog mask selectCall} {args : InputGrammar file.prefixBytes ReadExpression}
    {kind} {leaf : Grammar file.prefixBytes (ScalarTerm kind)} (inputs : InputArguments P args)
    (heads : EntryGrammar (WrittenArguments P) leaf) :
    EntryGrammar (WrittenArguments P) (primaries file ctx catalog mask selectCall args kind leaf) := by
  intro p r bound written
  cases written with
  | call _ reading => exact headerCallEntries inputs bound reading
  | leaf _ reading => exact heads bound reading

theorem integerLevelEntries {P} {file : OriginalFile} {ctx catalog mask prior}
    (inputs : ∀ mode, InputArguments P (prior.input mode))
    (child : ∀ mode, EntryGrammar (WrittenArguments P) (prior.integer mode)) (mode) :
    EntryGrammar (WrittenArguments P) (integerLevel file ctx catalog mask ctx.scalarNames prior mode) := by
  apply integerEntries
  intro p r bound source
  cases source with
  | grouped openAt read _ => have nested := child mode (symbol_extent bound openAt).2 read; exact nested
  | atom _ part =>
    apply primaryEntries (kind := .integer) (inputs mode) _ bound part
    intro k x b source
    apply elementEntries (component := integerComponent) _ (child .noElements) b source
    intro _ _ _ masked
    cases masked.2 <;> intro _ member <;> cases member

end Silver.ScalarFunctions.Occurrence.Mixed
