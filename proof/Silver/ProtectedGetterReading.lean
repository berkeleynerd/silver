module

public import Silver.ScalarOutputUserCall

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Getter
open PackageBindings ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarAssociations ScalarReadEffects ScalarExpression.Native

/-- A protected head owns only the top-level reference. Nested actuals use the
same ordinary expression grammar as at every other input association. -/
structure HeaderAt (text : Text) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (position : Nat) (kind : FunctionBindings.ScalarKind) (header : Header) : Prop where
  selected : ∃ id, header.callee = .packageFunction id ∧ Resolution.Selected catalog text ctx position .function id header.nameAfter
  result : ResultAllowed catalog header.callee kind
  opening : OpeningAt text.bytes catalog header.callee position header.nameAfter header.opening

theorem header_iff {text ctx catalog mask position kind header} :
    UserCall.implementation.head text ctx catalog mask position kind true = some header ↔ HeaderAt text ctx catalog position kind header := by
  unfold UserCall.Body.head
  constructor
  · intro accepted
    obtain ⟨⟨callee, after⟩, chosen, result⟩ := Option.bind_eq_some_iff.mp accepted
    dsimp only at result
    rw [UserCall.opening_eq] at result
    split at result
    · rename_i allowed
      obtain ⟨opening, parsed, rfl⟩ := Option.map_eq_some_iff.mp result
      exact ⟨Resolution.GetterHead.getter_iff.mp chosen, allowed, readOpening_iff.mp parsed⟩
    · contradiction
  · intro source
    cases header with
    | mk callee after opening =>
      have chosen := (Resolution.GetterHead.getter_iff (mask := mask)).mpr source.selected
      have opened := readOpening_iff.mpr source.opening
      simp only [chosen, Option.bind_some, UserCall.opening_eq, source.result, ↓reduceIte, opened, Option.map_some]

def read (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (g : InputGrammar file.prefixBytes ReadExpression) (position : Nat) (kind : FunctionBindings.ScalarKind) :
    Option (WrittenCall ReadExpression) := do
  let header ← UserCall.implementation.head file.text ctx catalog mask position kind true
  let args ← readArguments file.text catalog header.callee g.read header.nameAfter header.opening
  return ⟨header, args⟩

structure At (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (g : InputGrammar file.prefixBytes ReadExpression) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (call : WrittenCall ReadExpression) : Prop where
  header : HeaderAt file.text ctx catalog position kind call.header
  actuals : ArgumentsAt file.text catalog call.header.callee g call.header.nameAfter call.header.opening call.args

theorem HeaderAt.bounds {text ctx catalog position kind header} (w : HeaderAt text ctx catalog position kind header)
    (bounded : position ≤ text.bytes.length + 1) : position < header.nameAfter ∧ header.nameAfter ≤ text.bytes.length + 1 := by
  obtain ⟨_, _, selected⟩ := w.selected
  exact (selected.bounds bounded).2.2.2.2.2

theorem read_iff {file ctx catalog mask g position kind call} (bounded : position ≤ file.prefixBytes.length + 1) :
    read file ctx catalog mask g position kind = some call ↔ At file ctx catalog g position kind call := by
  constructor
  · intro result
    obtain ⟨h, gotten, rest⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨args, inputs, equal⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj equal
    have source := header_iff.mp gotten
    exact ⟨source, (readArguments_iff source.opening (source.bounds bounded).2).mp inputs⟩
  · rintro ⟨declared, inputs⟩
    have h := (header_iff (mask := mask)).mpr declared
    have a := (readArguments_iff declared.opening (declared.bounds bounded).2).mpr inputs
    simp only [read, h, Option.bind_eq_bind, Option.bind_some, a]
    rfl

/-- The actual ordering, completeness of the set of associated formals, and
physical extent follow from original argument punctuation and declarations. -/
theorem At.associations {file ctx catalog g position kind call} (source : At file ctx catalog g position kind call)
    (bounded : position ≤ file.prefixBytes.length + 1) :
    (call.args.written.map fun a => a.selection.formal).Perm
      (List.range' (sourceSignature catalog call.header.callee).formalFirst (sourceSignature catalog call.header.callee).count) ∧
    position < call.args.after ∧ call.args.after ≤ file.prefixBytes.length + 1 ∧
    ∀ a ∈ call.args.written, position < a.selection.payloadFirst ∧ a.selection.payloadFirst < a.input.after ∧ a.input.after < call.args.after :=
  arguments_from_head (source.header.bounds bounded).1 (source.header.bounds bounded).2 source.header.opening source.actuals

/-- Project the actual protected branch of `Read_User_Call`. Zero-argument
and multi-argument getters share the ordinary readers for actual results,
state reads, result bounds and the final operand count. -/
theorem full_projection (file : OriginalFile) (ctx : Predicate.ParseContext) (catalog : Visibility.Catalog)
    (mask : NameSpan) (watch : WatchedObject) (position : Nat) (kind : FunctionBindings.ScalarKind)
    (g : InputGrammar file.prefixBytes ReadExpression) (input : FunctionBindings.Formal → Nat → NativeInput.Result)
    (child : ∀ formal p, p ≤ file.prefixBytes.length + 1 →
      input formal p = NativeInput.projected ⟨ctx, catalog, watch⟩ (g.read formal p))
    (bounded : position ≤ file.prefixBytes.length + 1) :
    UserCall.implementation.eval file ctx catalog mask watch position kind input true =
      ((read file ctx catalog mask g position kind).map (UserCall.parsedCall file ctx catalog watch position kind)).getD fullInvalid := by
  unfold UserCall.Body.eval read
  cases chosen : UserCall.implementation.head file.text ctx catalog mask position kind true with
  | none => rfl
  | some h =>
    have source := header_iff.mp chosen
    have extent := source.bounds bounded
    have projected := UserCall.arguments_projection file.text catalog h.callee g ⟨ctx, catalog, watch⟩ input child source.opening extent.2
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [projected]
    cases result : readArguments file.text catalog h.callee g.read h.nameAfter h.opening with
    | none =>
      change UserCall.returned catalog watch h.callee kind NativeInput.invalid = fullInvalid
      simp only [UserCall.returned, OutputReadEffects.call_denotation, NativeInput.invalid, ite_true]
    | some args =>
      have original : At file ctx catalog g position kind ⟨h, args⟩ :=
        ⟨source, (readArguments_iff source.opening extent.2).mp result⟩
      exact (WrittenCall.mk h args).full_call_value_of_advanced (original.associations bounded).2.1 watch

end Silver.Packages.ProtectedObjects.Getter
