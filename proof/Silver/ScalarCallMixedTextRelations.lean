module

public import Silver.ScalarInitializerTextSource
public import Silver.ScalarCallMixedReachedConditions

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Initializers

def textOperator : TextKind → Predicate.Comparison → Option TextOperator
  | .character, op => some (.character op)
  | .string, .eq => some (.string false)
  | .string, .ne => some (.string true)
  | .string, _ => none

def textComparison (names : TextNames) (op : TextOperator) (left right : TextReading) : BooleanOperand :=
  .textCompare ⟨op, names, left.term, right.term⟩

inductive TextRelationAt {text : Source} (kind : TextKind) (names : TextNames)
    (g : Grammar text TextReading) (nonliteral : TextTerm → Bool) (p : Nat) : Parsed BooleanOperand → Prop
  | compared {left next op selected right} : g.At p left → (comparisons text).At left.after next op →
      textOperator kind op = some selected → g.At next right →
      (nonliteral left.value.term.term || nonliteral right.value.term.term) = true →
      TextRelationAt kind names g nonliteral p (left.binary (textComparison names selected) right)

def textRelations {text : Source} (kind : TextKind) (names : TextNames) (g : Grammar text TextReading)
    (nonliteral : TextTerm → Bool) : Grammar text BooleanOperand where
  read := fun p => do
    let left ← g.read p
    let (next, op) ← (comparisons text).read left.after
    let selected ← textOperator kind op
    let right ← g.read next
    if nonliteral left.value.term.term || nonliteral right.value.term.term then
      some (left.binary (textComparison names selected) right)
    else none
  At := TextRelationAt kind names g nonliteral
  recognizes := by
    intro p value bounded
    constructor
    · intro result
      obtain ⟨left, first, later⟩ := Option.bind_eq_some_iff.mp result
      obtain ⟨⟨next, op⟩, operator, remaining⟩ := Option.bind_eq_some_iff.mp later
      obtain ⟨selected, allowed, rest⟩ := Option.bind_eq_some_iff.mp remaining
      obtain ⟨right, second, last⟩ := Option.bind_eq_some_iff.mp rest
      split at last
      · rename_i named
        cases last
        have lhs := (g.recognizes bounded).mp first
        have stop := (g.bounds bounded lhs).2
        have mark := ((comparisons text).recognizes stop).mp operator
        exact .compared lhs mark allowed ((g.recognizes ((comparisons text).bounds stop mark).2).mp second) named
      · contradiction
    · intro source
      cases source with
      | compared left mark selected right named =>
          have endLeft := (g.bounds bounded left).2
          have startRight := ((comparisons text).bounds endLeft mark).2
          simp only [(g.recognizes bounded).mpr left, Bind.bind, Option.bind,
            ((comparisons text).recognizes endLeft).mpr mark, selected,
            (g.recognizes startRight).mpr right, named, ↓reduceIte]
  bounds := by
    intro p v bounded source
    cases source with
    | compared left mark _ right _ =>
        have a := g.bounds bounded left
        have b := (comparisons text).bounds a.2 mark
        have c := g.bounds b.2 right
        exact ⟨Nat.lt_trans a.1 (Nat.lt_trans b.1 c.1), c.2⟩

theorem textRelations_include {text : Source} {a b : Grammar text TextReading} {kind names nonliteral lower}
    (operands : a.IncludesFrom b lower) : (textRelations kind names a nonliteral).IncludesFrom
      (textRelations kind names b nonliteral) lower := by
  intro p v first bounded source
  cases source with
  | compared left mark op right named =>
      have l := a.bounds bounded left
      have gap := (comparisons text).bounds l.2 mark
      exact .compared (operands first bounded left) mark op (operands (by omega) gap.2 right) named

private theorem component_call (r : TextReading) {key} (called : key ∈ r.term.calls) :
    ∃ c ∈ r.components, key ∈ c.term.calls := by
  obtain ⟨operand, present, call⟩ := List.mem_flatMap.mp called
  rw [← r.integers] at present
  obtain ⟨c, member, rfl⟩ := List.mem_map.mp present
  exact ⟨c, member, call⟩

/-- Compose the actual integer occurrence tables returned by both source
operands, including both slice endpoints and every concatenated Image. -/
theorem text_pair_facts {file : OriginalFile} {caller names} {g : Grammar file.prefixBytes IntegerOperand}
    {p next : Nat} {left right : Parsed TextReading} (op : TextOperator)
    (started : file.first ≤ p) (ordered : left.after ≤ next)
    (l : TextParts g p left.after left.value.term) (r : TextParts g next right.after right.value.term)
    (lEntries : left.value.entries = componentEntries left.value.term.components)
    (rEntries : right.value.entries = componentEntries right.value.term.components)
    (metadata : names.Describes caller.shape) (source : g.Original caller ExpressionActual.integer) :
    Facts file caller ExpressionActual.boolean p (left.binary (textComparison names op) right) := by
  let cs := left.value.term.components ++ right.value.term.components
  have table : left.value.entries ++ right.value.entries = componentEntries cs := by
    simp only [cs, lEntries, rEntries, componentEntries, List.flatMap_append]
  have extents (c : Initializers.Component IntegerOperand) (member : c ∈ cs) :
      p ≤ c.start ∧ c.parsed.after ≤ right.after ∧ c.start ≤ file.prefixBytes.length + 1 ∧ g.At c.start c.parsed := by
    rcases List.mem_append.mp member with a | b
    · obtain ⟨first, advance, last, original⟩ := l.source c a
      have er := r.extent
      exact ⟨first, by omega, by omega, original⟩
    · obtain ⟨first, advance, last, original⟩ := r.source c b
      have el := l.extent
      have er := r.extent
      exact ⟨by omega, last, by omega, original⟩
  have originals (c : Initializers.Component IntegerOperand) (member : c ∈ cs) :
      Facts file caller ExpressionActual.integer c.start c.parsed :=
    let h := extents c member
    source (Nat.le_trans started h.1) h.2.2.1 h.2.2.2
  have sequence : cs.Pairwise (fun (a b : Initializers.Component IntegerOperand) => a.parsed.after ≤ b.start) := by
    refine List.pairwise_append.mpr ⟨l.ordered, r.ordered, ?_⟩
    intro a leftMember b rightMember
    exact Nat.le_trans (l.source a leftMember).2.2.1 (Nat.le_trans ordered (r.source b rightMember).1)
  refine ⟨⟨metadata, l.noArgument, r.noArgument⟩, ?_, ?_, ?_, ?_⟩
  · change UniqueSites (left.value.entries ++ right.value.entries)
    rw [table]
    exact component_tables_unique originals sequence
  · intro entry member
    change entry ∈ left.value.entries ++ right.value.entries at member
    rw [table] at member
    obtain ⟨c, present, found⟩ := List.mem_flatMap.mp member
    exact (originals c present).readable entry found
  · intro entry member
    change entry ∈ left.value.entries ++ right.value.entries at member
    rw [table] at member
    obtain ⟨c, present, found⟩ := List.mem_flatMap.mp member
    obtain ⟨unit, low, positive, high⟩ := (originals c present).inside entry found
    obtain ⟨start, stop, _⟩ := extents c present
    exact ⟨unit, Nat.le_trans (Nat.sub_le_sub_right start _) low, positive,
      Nat.le_trans high (Nat.sub_le_sub_right stop _)⟩
  · intro key called
    change key ∈ left.value.term.term.calls ++ right.value.term.term.calls at called
    have original : ∃ c ∈ cs, key ∈ c.term.calls := by
      rcases List.mem_append.mp called with first | second
      · obtain ⟨c, member, call⟩ := component_call _ first
        exact ⟨c, List.mem_append_left _ member, call⟩
      · obtain ⟨c, member, call⟩ := component_call _ second
        exact ⟨c, List.mem_append_right _ member, call⟩
    obtain ⟨c, present, call⟩ := original
    obtain ⟨e, listed, same⟩ := (originals c present).calls key call
    refine ⟨e, ?_, same⟩
    change e ∈ left.value.entries ++ right.value.entries
    rw [table]
    exact List.mem_flatMap.mpr ⟨c, present, listed⟩

end Silver.ScalarFunctions.Occurrence.Mixed
