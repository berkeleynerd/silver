module

public import Silver.ScalarCallReadEffectLocality
public import Silver.ScalarCallMixedInputs
public import Silver.PredicateFunctionCallMeaning

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageShape
open Occurrence Occurrence.Mixed Occurrence.ReadEffects.Locality Predicate

/-- The private call frame has no array objects. Every actual of every
nested occurrence belongs to the same caller and obeys the same restriction. -/
def Entries (entries : List (Entry ExpressionActual)) : Prop :=
  ∀ entry ∈ entries, ∀ arg ∈ entry.written, actualScalar arg.2.value

def Input (value : ReadExpression) : Prop := actualScalar value.term ∧ Entries value.nested

def ParsedShape (shape : α → Prop) (v : Mixed.Parsed α) : Prop :=
  shape v.value.term ∧ Entries v.value.entries

def GrammarShape (grammar : Grammar text α) (shape : α → Prop) : Prop :=
  ∀ {p v}, grammar.At p v → ParsedShape shape v

def InputShape (grammar : InputGrammar text ReadExpression) : Prop :=
  ∀ {formal p v}, grammar.At formal p v → Input v.value

theorem entries_nil : Entries [] := by simp [Entries]

theorem entries_append {a b} (left : Entries a) (right : Entries b) : Entries (a ++ b) := by
  intro entry member
  rcases List.mem_append.mp member with l | r
  · exact left entry l
  · exact right entry r

theorem call_entries {file : OriginalFile} {ctx catalog mask p kind call}
    {g : InputGrammar file.prefixBytes ReadExpression}
    (source : WrittenCallAt file.text ctx catalog mask g p kind call) (children : InputShape g) :
    Entries (call.entry file p kind ReadExpression.term :: call.nested) := by
  have args (a : WrittenInput ReadExpression) (member : a ∈ call.args.written) : Input a.input.value :=
    children (source.payloads a member)
  intro entry member written belongs
  rcases List.mem_cons.mp member with rfl | nested
  · obtain ⟨a, present, rfl⟩ := List.mem_map.mp belongs
    exact (args a present).1
  · obtain ⟨a, present, earlier⟩ := List.mem_flatMap.mp nested
    exact (args a present).2 entry earlier written belongs

theorem chain_shape {text : Source} {tokens : OperatorGrammar text σ} {first next : Grammar text α}
    {op : σ → α → α → α} {shape : α → Prop} (head : GrammarShape first shape) (rest : GrammarShape next shape)
    (combine : ∀ k a b, shape a → shape b → shape (op k a b)) : GrammarShape (chain tokens first next op) shape := by
  rintro p result ⟨initial, parsed, tail⟩
  have shaped := head parsed
  clear parsed
  induction tail with
  | stop => exact shaped
  | next token child _ ih =>
    have right := rest child
    exact ih ⟨combine _ _ _ shaped.1 right.1, entries_append shaped.2 right.2⟩

theorem group_shape {text : Source} {head child : Grammar text α} {group : α → α} {shape : α → Prop}
    (base : GrammarShape head shape) (nested : GrammarShape child shape)
    (wrap : ∀ a, shape a → shape (group a)) : GrammarShape (groups head child group) shape := by
  intro p v source
  cases source with
  | atom _ parse => exact base parse
  | grouped _ parse _ => exact ⟨wrap _ (nested parse).1, (nested parse).2⟩

theorem factors_shape {g : Grammar text IntegerOperand} (head : GrammarShape g integerScalar) :
    GrammarShape (factors g) integerScalar := by
  intro p v source
  cases source with
  | primary _ parse => exact head parse
  | absolute _ parse => exact ⟨(head parse).1, (head parse).2⟩

theorem integer_shape {g : Grammar text IntegerOperand} (head : GrammarShape g integerScalar) (sign : Bool) :
    GrammarShape (integers g sign) integerScalar := by
  have binary (op : BinaryOperator) (a b) (x : integerScalar a) (y : integerScalar b) :
      integerScalar (.binary op a b) := ⟨x, y⟩
  have term : GrammarShape (terms g) integerScalar :=
    chain_shape (factors_shape head) (factors_shape head) binary
  have signed : GrammarShape (signedTerms (terms g) sign) integerScalar := by
    intro p v source
    cases source with
    | ordinary _ _ _ parse => exact term parse
    | minimum => exact ⟨rfl, entries_nil⟩
    | signed _ _ _ _ parse => exact ⟨(term parse).1, (term parse).2⟩
  intro p r parsed
  exact chain_shape (tokens := integerOperators text .adding) signed term binary parsed

theorem objects_shape (text : Source) (names : ScalarExpression.Environment) (arrays : ArrayBindings.Table)
    (mask : PackageBindings.NameSpan) : GrammarShape (objects text names arrays mask) integerScalar := by
  intro p v source
  cases source with
  | ordinary original => cases original <;> exact ⟨rfl, entries_nil⟩
  | shape => exact ⟨rfl, entries_nil⟩

theorem elements_shape {text : Source} {component : Component α} {ns tab mask contextMask mode}
    {base : Grammar text α} {index : Grammar text IntegerOperand} {shape : α → Prop}
    (empty : tab.items = []) (leaves : GrammarShape base shape) :
    GrammarShape (elementsOf component ns tab mask contextMask mode base index) shape := by
  intro p v source
  cases source with
  | leaf parse => exact leaves parse
  | indexed _ original _ _ =>
    obtain ⟨ref, _, allowed, _, _⟩ := original
    have absent : Mixed.arrayIndex text tab ref = 0 := by
      unfold Mixed.arrayIndex
      rw [empty]
      rfl
    exact (allowed.2.2.2.2.2.1 absent).elim

theorem primaries_shape {file : OriginalFile} {ctx catalog mask selectCall kind} {child : InputGrammar file.prefixBytes ReadExpression}
    {leaf : Grammar file.prefixBytes (ScalarTerm kind)}
    (base : GrammarShape leaf (fun term => actualScalar (embedScalar kind term))) (args : InputShape child) :
    GrammarShape (primaries file ctx catalog mask selectCall child kind leaf) (fun term => actualScalar (embedScalar kind term)) := by
  intro p v source
  cases source with
  | leaf _ parsed => exact base parsed
  | call _ written =>
    refine ⟨?_, call_entries written args⟩
    cases kind <;> trivial

theorem integer_level {file : OriginalFile} {ctx catalog mask names} {previous : Mixed.Readers file.prefixBytes}
    (empty : ctx.arrayNames = []) (children : ∀ mode, InputShape (previous.input mode))
    (groups : ∀ mode, GrammarShape (previous.integer mode) integerScalar) (mode) :
    GrammarShape (integerLevel file ctx catalog mask names previous mode) integerScalar := by
  apply integer_shape
  refine group_shape (group := IntegerOperand.unary .grouped) ?_ (groups mode) (fun _ h => h)
  refine primaries_shape (kind := .integer) ?_ (children mode)
  let contextMask : PackageBindings.NameSpan := ⟨ctx.maskFirst, ctx.maskAfter⟩
  let plain := objects file.prefixBytes names ctx.arrayTable mask
  have plainShape : GrammarShape (unmasked contextMask plain) integerScalar := by
    intro p v parsed
    exact objects_shape file.prefixBytes names ctx.arrayTable mask parsed.2
  intro p v source
  exact elements_shape (component := integerComponent) (shape := integerScalar) (tab := ctx.arrayTable)
    empty plainShape source

theorem materialized_shape {file : OriginalFile} {ctx catalog mask p kind call}
    {g : InputGrammar file.prefixBytes ReadExpression}
    (source : WrittenCallAt file.text ctx catalog mask g p kind call) (children : InputShape g) :
    Input (call.materialize file p kind) := by
  refine ⟨?_, call_entries source children⟩
  cases kind <;> exact True.intro

theorem existing_condition {condition : Predicate.Condition} {validityAllowed : Bool}
    (source : frameCondition [] condition validityAllowed = true) :
    conditionScalar condition := by
  induction condition with
  | inputValid | booleanLiteral | booleanName => trivial
  | scalarCompare => exact Bool.and_eq_true_iff.mp source
  | parenthesized _ ih | negated _ ih => exact ih source
  | andThen _ _ ihl ihr | orElse _ _ ihl ihr | eager _ _ _ ihl ihr | booleanCompare _ _ _ ihl ihr =>
    exact ⟨ihl (Bool.and_eq_true_iff.mp source).1, ihr (Bool.and_eq_true_iff.mp source).2⟩
  | booleanArrayRead | lengthCompare | stringCompare | characterCompare => contradiction

theorem inherited_shape {text : Source} {ctx : Predicate.ParseContext} {facts}
    (closed : ClosedFunctionContext ctx) (tv : Compose.Expressions.ValidText text) (nv : Compose.Expressions.ValidNames text ctx.names) :
    InputShape (inheritedGrammar text ctx facts tv nv) := by
  intro f p v source
  cases source with
  | @payload actual after original =>
    have safe := actual_source_scalar closed original
    refine ⟨?_, entries_nil⟩
    cases actual with
    | integer expr => exact safe
    | boolean condition => exact existing_condition safe
    | array => contradiction

theorem depth_shape {file : OriginalFile} {ctx catalog mask names} {base : ScalarExpression.ArrayReadMode → InputGrammar file.prefixBytes ReadExpression}
    (empty : ctx.arrayNames = []) (leaves : ∀ mode, InputShape (base mode)) (fuel : Nat) :
    let readers := depth file ctx catalog mask names base fuel
    (∀ mode, InputShape (readers.input mode)) ∧ ∀ mode, GrammarShape (readers.integer mode) integerScalar := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ h => False.elim h⟩
  | succ fuel ih =>
    have integers := integer_level (file := file) (catalog := catalog) (mask := mask) (names := names) empty ih.1 ih.2
    refine ⟨?_, integers⟩
    intro mode f p v source
    change (if integerFormal f then _ else _) at source
    split at source
    · obtain ⟨r, parsed, rfl⟩ := source
      exact integers mode parsed
    · cases source with
      | leaf _ parse => exact leaves mode parse
      | call _ parse => exact materialized_shape parse (ih.1 mode)

end Silver.ScalarFunctions.ExpressionFunctions.PackageShape
