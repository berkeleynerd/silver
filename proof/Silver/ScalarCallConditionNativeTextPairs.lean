module

public import Silver.ScalarCallConditionNativeCharacter
public import Silver.ScalarCallReachedRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Predicate Initializers ScalarReadEffects

private theorem operand_length {file : OriginalFile} (caller : Caller) (names : TextNames)
    (bodies : Bodies) (flow : Flow) (v : TextReading) (all : List (Initializers.Component IntegerOperand))
    (member : ∀ c ∈ v.components, c ∈ all)
    (original : ∀ c ∈ all, Facts file caller ExpressionActual.integer c.start c.parsed)
    (ordered : all.Pairwise (fun c d => c.parsed.after ≤ d.start))
    (within : v.components.Pairwise (fun c d => c.parsed.after ≤ d.start)) :
    let check := fun cs => checkAt (expressionActualOps caller) (componentEntries cs) bodies
    v.term.inferLength names caller (check v.components) flow = v.term.inferLength names caller (check all) flow := by
  let ops := expressionActualOps caller
  have facts := fun c (m : c ∈ v.components) => original c (member c m)
  have check : SameCalls v.term.calls (checkAt ops (componentEntries v.components) bodies)
      (checkAt ops (componentEntries all) bodies) := by
    intro key used input
    obtain ⟨term, present, called⟩ := List.mem_flatMap.mp used
    rw [← v.integers] at present
    obtain ⟨c, one, rfl⟩ := List.mem_map.mp present
    have localTable := (component_calls facts within one ops bodies bodies).1 key called input
    have wholeTable := (component_calls original ordered (member c one) ops bodies bodies).1 key called input
    exact localTable.symm.trans wholeTable
  let empty : Evaluator := fun _ _ => none
  exact (text_calls_congr names caller (ea := empty) (eb := empty) v.term check (fun _ _ _ => rfl) flow
    (fun _ => TextValue.canonical []) ⟨Bindings.emptyValues, [], false, Integer.emptyStore, Boolean.emptyStore⟩).1

/-- Both source operands may use calls in subscripts, slice endpoints and
Image expressions. Checking each one's lengths gives the same answer after
their original call tables are joined, including when either check fails. -/
theorem text_pair_lengths {file : OriginalFile} (ctx : ParseContext) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) {kind p q} {left right : Parsed TextReading}
    (start : file.first ≤ p) (pBound : p ≤ file.prefixBytes.length + 1) (qBound : q ≤ file.prefixBytes.length + 1)
    (order : left.after ≤ q) (source : g.Original (callerAt ctx) ExpressionActual.integer)
    (l : (textGrammar ctx g kind).At p left) (r : (textGrammar ctx g kind).At q right) :
    let caller := callerAt ctx
    let check := fun entries => checkAt (expressionActualOps caller) entries bodies
    let infer := fun (v : Parsed TextReading) entries => v.value.term.term.inferLength (TextNames.ofBindings ctx.names) caller (check entries) flow
    let both := left.value.entries ++ right.value.entries
    infer left left.value.entries = infer left both ∧ infer right right.value.entries = infer right both := by
  let grammar := textGrammar ctx g kind
  have a := textGrammar_original pBound ((grammar.recognizes pBound).mpr l)
  have b := textGrammar_original qBound ((grammar.recognizes qBound).mpr r)
  have x := a.source.parts pBound
  have y := b.source.parts qBound
  let all := left.value.term.components ++ right.value.term.components
  have original (c : Initializers.Component IntegerOperand) (m : c ∈ all) : Facts file (callerAt ctx) ExpressionActual.integer c.start c.parsed := by
    rcases List.mem_append.mp m with first | last
    · obtain ⟨lo, next, hi, child⟩ := x.source c first
      have endAt := x.extent.2
      exact source (by omega) (by omega) child
    · obtain ⟨lo, next, hi, child⟩ := y.source c last
      have leftEnd := x.extent.1
      have rightEnd := y.extent.2
      exact source (by omega) (by omega) child
  have ordered : all.Pairwise (fun c d => c.parsed.after ≤ d.start) := by
    refine List.pairwise_append.mpr ⟨x.ordered, y.ordered, ?_⟩
    intro c cm d dm
    exact Nat.le_trans (x.source c cm).2.2.1 (Nat.le_trans order (y.source d dm).1)
  let lengths := operand_length (file := file) (callerAt ctx) (TextNames.ofBindings ctx.names) bodies flow
  have first := lengths _ all (fun _ m => List.mem_append_left _ m) original ordered x.ordered
  have second := lengths _ all (fun _ m => List.mem_append_right _ m) original ordered y.ordered
  simpa only [a.entries, b.entries, all, componentEntries, List.flatMap_append] using And.intro first second

theorem effects_text_pair (origin : ReadEffects.Context) (op : TextOperator) (left right : Parsed TextReading)
    (yes no : ActiveFlow) :
    effects origin ⟨left.binary (textComparison (TextNames.ofBindings origin.names.names) op) right, yes, no⟩ =
      unionReads (OutputStatement.textReads origin left) (OutputStatement.textReads origin right) := by
  simp only [effects, textComparison, Parsed.binary, ReadEffects.complete, ReadEffects.actual, ReadEffects.boolean,
    OutputStatement.textReads, List.map_append, ReadEffects.collect, collectReads_append]
  rw [unionReads_assoc, ← unionReads_assoc _ _ (collectReads _), unionReads_comm
    (ReadEffects.text origin right.value.term.term) (collectReads _), unionReads_assoc, unionReads_assoc]

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
