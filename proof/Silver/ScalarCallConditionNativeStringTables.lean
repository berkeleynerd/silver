module

public import Silver.ScalarCallConditionNativeStringOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
open Compose Initializers Predicate OutputStatement

/-- Every Integer occurrence inside either written String leaf sees the
same inferred interval after the two original call tables are combined. -/
theorem comparison_component_checks {file : OriginalFile} (ctx : ParseContext) (g : Grammar file.prefixBytes IntegerOperand)
    (bodies : Bodies) (flow : Flow) {kind p q} {left right : Parsed TextReading}
    (start : file.first ≤ p) (pBound : p ≤ file.prefixBytes.length + 1) (qBound : q ≤ file.prefixBytes.length + 1)
    (order : left.after ≤ q) (source : g.Original (callerAt ctx) ExpressionActual.integer)
    (lhs : (textGrammar ctx g kind).At p left) (rhs : (textGrammar ctx g kind).At q right) :
    let checker := checkAt (expressionActualOps (callerAt ctx)) (left.value.entries ++ right.value.entries) bodies
    ComponentChecks ctx bodies flow left.value.term.components checker ∧
      ComponentChecks ctx bodies flow right.value.term.components checker := by
  let grammar := textGrammar ctx g kind
  have leftSource := textGrammar_original pBound ((grammar.recognizes pBound).mpr lhs)
  have rightSource := textGrammar_original qBound ((grammar.recognizes qBound).mpr rhs)
  have a := leftSource.source.parts pBound
  have b := rightSource.source.parts qBound
  let all := left.value.term.components ++ right.value.term.components
  have original (c : Initializers.Component IntegerOperand) (member : c ∈ all) :
      Facts file (callerAt ctx) ExpressionActual.integer c.start c.parsed := by
    rcases List.mem_append.mp member with first | last
    · obtain ⟨lo, _, hi, parsed⟩ := a.source c first
      have endAt := a.extent.2
      exact source (by omega) (by omega) parsed
    · obtain ⟨lo, _, hi, parsed⟩ := b.source c last
      have leftEnd := a.extent.1
      have endAt := b.extent.2
      exact source (by omega) (by omega) parsed
  have ordered : all.Pairwise (fun c d => c.parsed.after ≤ d.start) := by
    refine List.pairwise_append.mpr ⟨a.ordered, b.ordered, ?_⟩
    intro c leftMember d rightMember
    exact Nat.le_trans (a.source c leftMember).2.2.1 (Nat.le_trans order (b.source d rightMember).1)
  have checks : ComponentChecks ctx bodies flow all (checkAt (expressionActualOps (callerAt ctx)) (componentEntries all) bodies) :=
    fun c member => (integer_component_results original ordered member bodies bodies flow ⟨default, [], false, default, default⟩).1
  dsimp only
  rw [leftSource.entries, rightSource.entries]
  have tables : componentEntries all = componentEntries left.value.term.components ++ componentEntries right.value.term.components :=
    List.flatMap_append
  rw [← tables]
  exact ⟨fun c member => checks c (List.mem_append_left _ member), fun c member => checks c (List.mem_append_right _ member)⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative
