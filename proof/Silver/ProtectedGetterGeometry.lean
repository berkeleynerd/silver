module

public import Silver.ProtectedGetterReading
public import Silver.ScalarCallSourceTable
public import Silver.ComposeStringDeclarations

@[expose] public section

namespace Silver.Packages.ProtectedObjects
open Compose PackageBindings ScalarFunctions ScalarFunctions.Occurrence

theorem Resolution.Selected.first {scope text ctx position kind identity after}
    (source : Resolution.Selected scope text ctx position kind identity after)
    (bounded : position ≤ text.bytes.length + 1) :
    position ≤ skipAt text.bytes position ∧ skipAt text.bytes position < after := by
  have skipped := QualifiedNames.skip_bounds text.bytes position bounded
  obtain ⟨present, _, selected, route, rfl, advanced, _⟩ := source.head
  have ref := QualifiedNames.read_success text.bytes (QualifiedNames.skip text.bytes position) skipped.2
    (by rw [QualifiedNames.read_skipped]; exact present)
  rw [QualifiedNames.read_skipped] at ref
  refine ⟨skipped.1, ?_⟩
  rcases route with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
  · let dot := fixedAfter text.bytes (QualifiedNames.read text.bytes position).after "." false
    have name : nameAfter text.bytes (skipAt text.bytes dot) ≠ 0 :=
      Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advanced)
    have last := Expressions.model_name_advances text.bytes (skipAt text.bytes dot) name
    have token : dot ≠ 0 := by
      intro zero
      simp only [zero, skipAt, ↓reduceIte] at last
      omega
    have moved := Expressions.model_fixed_advances text.bytes
      (QualifiedNames.read text.bytes position).after "." false ref.2.2.2 (by decide) token
    have tokenBound := fixedAfter_result_bound text.bytes
      (QualifiedNames.read text.bytes position).after "." false (by decide)
    have inner := QualifiedNames.skip_bounds text.bytes dot tokenBound
    exact Nat.lt_trans ref.2.2.1 (Nat.lt_trans moved (Nat.lt_of_le_of_lt inner.1 last.2))
  · exact ref.2.2.1

namespace Getter

theorem At.payloads {file ctx catalog g position kind call}
    (source : At file ctx catalog g position kind call) :
    ∀ arg ∈ call.args.written, g.At (sourceFormal catalog call.header.callee arg.selection.formal)
      arg.selection.payloadFirst arg.input := by
  rcases call with ⟨⟨callee, after, opening⟩, args⟩
  have actuals := source.actuals
  dsimp only at actuals ⊢
  cases actuals with
  | bare => simp
  | inputs rows => exact rows.all_payloads

/-- The complete qualified getter head precedes every actual. Its physical
span and formal permutation come from that head and the original punctuation. -/
theorem At.entry_bounds {file ctx catalog g position kind call}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid) (meaning : ReadExpression → β) :
    let entry := call.entry file position kind meaning
    0 < entry.key.site.span.first ∧ entry.key.site.span.first < entry.key.site.span.after ∧
      entry.key.site.span.after ≤ file.source.length + 1 ∧
      (entry.written.map Prod.fst).Perm
        (List.range' (sourceSignature catalog call.header.callee).formalFirst (sourceSignature catalog call.header.callee).count) ∧
      ∀ arg ∈ entry.written, entry.key.site.span.first < arg.2.span.first ∧
        arg.2.span.first < arg.2.span.after ∧ arg.2.span.after < entry.key.site.span.after := by
  obtain ⟨_, _, selected⟩ := source.header.selected
  have first := selected.first bounded
  obtain ⟨permutation, ordered, finished, payloads⟩ :=
    arguments_from_head first.2 (source.header.bounds bounded).2 source.header.opening source.actuals
  have inside : file.Contains ⟨skipAt file.prefixBytes position, call.args.after⟩ :=
    ⟨Nat.le_trans started first.1, ordered, finished⟩
  have span := file.site_bounds valid inside
  refine ⟨span.1, span.2.1, span.2.2, ?_, ?_⟩
  · simpa only [WrittenCall.entry, List.map_map, Function.comp_def] using permutation
  · intro pair member
    obtain ⟨arg, present, rfl⟩ := List.mem_map.mp member
    obtain ⟨starts, progress, ends⟩ := payloads arg present
    dsimp only [WrittenCall.entry, OriginalFile.site]
    have lower := inside.1
    change skipAt file.prefixBytes position < arg.selection.payloadFirst at starts
    change file.first ≤ skipAt file.prefixBytes position at lower
    omega

/-- Protected getters build the same nested occurrence table from their own
head and actuals. No ordinary-head syntax witness is an input. -/
theorem At.materialize_in_unit {file ctx catalog g position kind call caller}
    (source : At file ctx catalog g position kind call)
    (started : file.first ≤ position) (bounded : position ≤ file.prefixBytes.length + 1)
    (valid : file.Valid)
    (operands : ∀ formal p value, position < p → p ≤ file.prefixBytes.length + 1 →
      g.At formal p value → PayloadFacts file caller p value) :
    PayloadFacts file caller position ⟨call.args.after, call.materialize file position kind⟩ := by
  have bounds := source.entry_bounds started bounded valid ReadExpression.term
  apply call.materialize_facts position kind (QualifiedNames.skip_bounds _ _ bounded).1
    ⟨bounds.1, bounds.2.1, bounds.2.2.1, bounds.2.2.2.2⟩
    (source.actuals.separated source.header.opening (source.header.bounds bounded).2)
  intro arg member
  have limits := (source.associations bounded).2.2
  have item := limits.2 arg member
  exact operands _ _ _ item.1 (by omega) (source.payloads arg member)

end Getter
end Silver.Packages.ProtectedObjects
