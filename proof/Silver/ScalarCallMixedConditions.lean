module

public import Silver.ScalarCallMixedRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed

def notToken (text : Source) : OperatorGrammar text Unit := terminal text "not" true () (by decide)

inductive NotAt {text : Source} (primary : Grammar text BooleanOperand) (p : Nat) : Parsed BooleanOperand → Prop
  | primary {v} : (¬ ∃ after token, (notToken text).At p after token) → primary.At p v → NotAt primary p v
  | negated {after v} : (notToken text).At p after () → primary.At after v →
      NotAt primary p (v.unary .negated v.after)

def booleanFactors {text : Source} (primary : Grammar text BooleanOperand) : Grammar text BooleanOperand where
  read := fun p =>
    match (notToken text).read p with
    | none => primary.read p
    | some (after, ()) => (primary.read after).map fun v => v.unary .negated v.after
  At := NotAt primary
  recognizes := by
    intro p v bounded
    constructor
    · intro read
      split at read
      · exact .primary (((notToken text).absent_iff bounded).mp (by assumption)) ((primary.recognizes bounded).mp read)
      · rename_i after token
        obtain ⟨v, inside, rfl⟩ := Option.map_eq_some_iff.mp read
        have original := ((notToken text).recognizes bounded).mp token
        exact .negated original ((primary.recognizes ((notToken text).bounds bounded original).2).mp inside)
    · intro source
      cases source with
      | primary absent inner => simp only [((notToken text).absent_iff bounded).mpr absent, (primary.recognizes bounded).mpr inner]
      | negated token inner =>
        simp only [((notToken text).recognizes bounded).mpr token, (primary.recognizes ((notToken text).bounds bounded token).2).mpr inner,
          Option.map_some]
  bounds := by
    intro p v bounded source
    cases source with
    | primary _ original => exact primary.bounds bounded original
    | negated token original =>
      have mark := (notToken text).bounds bounded token
      have child := primary.bounds mark.2 original
      exact ⟨Nat.lt_trans mark.1 child.1, child.2⟩

theorem booleanFactors_original {file : OriginalFile} {caller} {primary : Grammar file.prefixBytes BooleanOperand}
    (leaves : primary.Original caller ExpressionActual.boolean) : (booleanFactors primary).Original caller ExpressionActual.boolean := by
  intro p value first bounded source
  cases source with
  | primary _ original => exact leaves first bounded original
  | negated token original =>
    have mark := (notToken file.prefixBytes).bounds bounded token
    exact unary_facts (leaves (by omega) mark.2 original) (Nat.le_of_lt mark.1) (Nat.le_refl _) (fun h => h) (fun _ h => h)

theorem booleanFactors_include {text : Source} {a b : Grammar text BooleanOperand} {lower}
    (leaves : a.IncludesFrom b lower) : (booleanFactors a).IncludesFrom (booleanFactors b) lower := by
  intro p v first bounded source
  cases source with
  | primary absent original => exact .primary absent (leaves first bounded original)
  | negated token original =>
    have mark := (notToken text).bounds bounded token
    exact .negated token (leaves (by omega) mark.2 original)

def logicalTerm : Predicate.ChainKind → BooleanOperand → BooleanOperand → BooleanOperand
  | .shortAnd => .shortCircuit true
  | .shortOr => .shortCircuit false
  | .eagerAnd => .eager (.eager .and)
  | .eagerOr => .eager (.eager .or)
  | .eagerXor => .eager (.eager .xor)

/-- The original extent is needed by the existing xor restriction, which
also examines the contents of nested calls in either operand. -/
structure LogicalPart where
  term : BooleanOperand
  start : Nat
  after : Nat
  previous : Option Predicate.ChainKind
  allowed : Bool

def label (p : Nat) (v : Parsed BooleanOperand) : Parsed LogicalPart :=
  v.unary (fun term => ⟨term, p, v.after, none, true⟩) v.after

def labeled {text : Source} (g : Grammar text BooleanOperand) : Grammar text LogicalPart where
  read := fun p => (g.read p).map (label p)
  At := fun p v => ∃ term, g.At p term ∧ label p term = v
  recognizes := by
    intro p v bounded
    simp only [Option.map_eq_some_iff, g.recognizes bounded]
  bounds := by
    rintro p v bounded ⟨term, original, rfl⟩
    exact g.bounds bounded original

def extendLogical (text : Source) (op : Predicate.ChainKind) (a b : LogicalPart) : LogicalPart :=
  let uniform := a.previous.isNone || a.previous == some op
  let allowedXor := op != .eagerXor || (Predicate.xorFree text a.start a.after && Predicate.xorFree text b.start b.after)
  ⟨logicalTerm op a.term b.term, a.start, b.after, some op, a.allowed && b.allowed && uniform && allowedXor⟩

def unlabeled (v : Parsed LogicalPart) : Parsed BooleanOperand := v.unary LogicalPart.term v.after

def logicalParts {text : Source} (g : Grammar text BooleanOperand) : Grammar text LogicalPart :=
  chain (logical text) (labeled g) (labeled g) (extendLogical text)

def conditions {text : Source} (relation : Grammar text BooleanOperand) : Grammar text BooleanOperand where
  read := fun p => (logicalParts relation).read p >>= fun v => if v.value.term.allowed then some (unlabeled v) else none
  At := fun p value => ∃ v, (logicalParts relation).At p v ∧ v.value.term.allowed = true ∧ unlabeled v = value
  recognizes := by
    intro p value bounded
    constructor
    · intro read
      obtain ⟨v, parsed, done⟩ := Option.bind_eq_some_iff.mp read
      split at done
      · cases done
        exact ⟨v, ((logicalParts relation).recognizes bounded).mp parsed, by assumption, rfl⟩
      · contradiction
    · rintro ⟨v, parsed, allowed, rfl⟩
      exact Option.bind_eq_some_iff.mpr ⟨v, ((logicalParts relation).recognizes bounded).mpr parsed, by simp [allowed]⟩
  bounds := by
    rintro p v bounded ⟨term, original, _, rfl⟩
    exact (logicalParts relation).bounds bounded original

def embedPart (part : LogicalPart) : ExpressionActual := .boolean part.term

theorem labeled_original {file : OriginalFile} {caller} {g : Grammar file.prefixBytes BooleanOperand}
    (leaves : g.Original caller ExpressionActual.boolean) : (labeled g).Original caller embedPart := by
  rintro p value first bounded ⟨v, source, rfl⟩
  exact leaves first bounded source

theorem conditions_original {file : OriginalFile} {caller} {relation : Grammar file.prefixBytes BooleanOperand}
    (source : relation.Original caller ExpressionActual.boolean) : (conditions relation).Original caller ExpressionActual.boolean := by
  rintro p value started bounded ⟨v, parts, _, rfl⟩
  have ok : (logicalParts relation).Original caller embedPart := by
    apply chain_original (labeled_original source) (labeled_original source)
    · intro op a b l r
      cases op <;> exact ⟨l, r⟩
    · intro op a b key present
      cases op <;> exact List.mem_append.mp present
  exact ok started bounded parts

theorem conditions_include {text : Source} {a b : Grammar text BooleanOperand} {lower} (leaves : a.IncludesFrom b lower) :
    (conditions a).IncludesFrom (conditions b) lower := by
  have app : (labeled a).IncludesFrom (labeled b) lower := by
    rintro p v first bounded ⟨r, original, rfl⟩
    exact ⟨r, leaves first bounded original, rfl⟩
  rintro p v first bounded ⟨r, parts, allowed, rfl⟩
  exact ⟨r, chain_includes app app first bounded parts, allowed, rfl⟩

end Silver.ScalarFunctions.Occurrence.Mixed
