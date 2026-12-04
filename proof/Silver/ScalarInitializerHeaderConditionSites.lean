module

public import Silver.ScalarInitializerReachedReaders
public import Silver.ScalarCallOriginalTextRelations

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate Compose Initializers

/-- A comparison retains the read of both original operands, the reached
branch facts and the native prefix decision at its own cursor. -/
def TextSite (text : Source) (ctx : ParseContext) (rel : TextRelation) : Prop :=
  rel.names = TextNames.ofBindings ctx.names ∧
    ∃ g kind model bodies facts p reading, TextConditionAt (text := text) ctx g kind model bodies facts p reading ∧
      reading.original.value.term = .textCompare rel

def HeaderConditionSites (text : Source) (ctx : ParseContext) : BooleanOperand → Prop
  | .existing c => match c with
    | .inputValid => ctx.argumentEffectsAllowed = true
    | .booleanLiteral _ | .booleanName _ => True
    | .lengthCompare _ left _ => ∃ info, ctx.names.get left = some info
    | _ => False
  | .textCompare r => TextSite text ctx r
  | .grouped inner | .negated inner => HeaderConditionSites text ctx inner
  | .eager _ left right | .shortCircuit _ left right => HeaderConditionSites text ctx left ∧ HeaderConditionSites text ctx right
  | .call _ | .indexed .. | .scalarCompare .. => True

private abbrev SitesAt (ctx : ParseContext) (g : ConditionGrammar text) :=
  ∀ {facts p r}, g.At facts p r → HeaderConditionSites text ctx r.original.value.term

private theorem groupSites {ctx : ParseContext} {leaf child : ConditionGrammar text}
    (heads : SitesAt ctx leaf) (nested : SitesAt ctx child) : SitesAt ctx (conditionGroups leaf child) := by
  intro _ _ _ source
  cases source with
  | atom _ first => exact heads first
  | group _ inner _ => have sites := nested inner; exact sites

private theorem factorSites {ctx : ParseContext} {g : ConditionGrammar text}
    (part : SitesAt ctx g) : SitesAt ctx (conditionFactors g) := by
  intro _ _ _ source
  cases source with
  | primary _ first | negated _ first => have sites := part first; exact sites

private theorem comparisonSites {ctx : ParseContext} {g : ConditionGrammar text}
    (part : SitesAt ctx g) : SitesAt ctx (conditionComparisons g) := by
  intro _ _ _ source
  cases source with
  | single first _ => exact part first
  | compared left _ _ right => exact ⟨part left, part right⟩

private theorem chainSites {ctx : ParseContext} {g : ConditionGrammar text} (part : SitesAt ctx g) :
    SitesAt ctx (conditionChain g) := by
  rintro f p r ⟨head, parsed, tail⟩
  have first := part parsed
  clear parsed
  generalize (none : Option ChainKind) = previous at tail
  induction tail with
  | stop => exact first
  | @next _ l _ op r _ _ _ rhs _ _ ih =>
    apply ih
    cases op <;> exact ⟨first, part rhs⟩

private theorem textSites {ctx : ParseContext} {g : ActiveFlow → Grammar text IntegerOperand} {kind model bodies} :
    SitesAt ctx (reachedText ctx g kind model bodies) := by
  intro facts p reading source
  have original := source
  obtain ⟨_, written, rel, _, _, relation, _⟩ := source
  change HeaderConditionSites _ _ reading.original.value.term
  rw [relation]
  have fromNames : rel.names = TextNames.ofBindings ctx.names := by
    generalize rEq : reading.original = parsed at written relation
    cases written with
    | compared _ _ _ _ _ => exact (congrArg TextRelation.names (BooleanOperand.textCompare.inj relation)).symm
  exact ⟨fromNames, g facts, kind, model, bodies, facts, p, reading, original, relation⟩

private theorem levelSites {file : OriginalFile} {ctx catalog mask model bodies lengths prior}
    (lengthAt : SitesAt ctx lengths) (children : ∀ mode, SitesAt ctx (prior.condition mode)) (mode) :
    SitesAt ctx ((reachedLevel file ctx catalog mask model bodies lengths prior).condition mode) := by
  apply chainSites
  let args := fun f => prior.atFlow ctx mask model bodies f
  let ints := fun f => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args f) mode)
  let leaf := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode) (prior.integer .noElements) model bodies
  let prim := conditionGroups (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) (prior.condition mode)
  have heads : SitesAt ctx (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) := by
    intro facts p r source
    rcases source with ordinary | ⟨_, _, arguments, _, rfl⟩
    · generalize termEq : r.original.value.term = term
      have shape := termEq ▸ flagLeaves_shape ordinary.1
      cases shape <;> trivial
    · exact arguments
  let alternatives := fun kind => match kind with
    | RelationKind.boolean => conditionComparisons (conditionFactors prim)
    | .integer => reachedScalar ctx ints model bodies
    | .string => reachedText ctx ints .string model bodies
    | .character => reachedText ctx ints .character model bodies
    | .length => lengths
  have each (kind : RelationKind) : SitesAt ctx (alternatives kind) := by
    cases kind with
    | boolean => exact comparisonSites (factorSites (groupSites heads (children mode)))
    | integer =>
      rintro facts p ⟨parsed, yes, no⟩ ⟨original, _⟩
      cases original with
      | single _ _ impossible => contradiction
      | compared left _ compare right => cases compare; trivial
    | string | character => exact textSites
    | length => exact lengthAt
  intro facts p r source
  exact each (relationKind file ctx catalog mask p) source

/-- Every nested reached Boolean comparison, including each Boolean-array
component, uses the original frame's text names. Its stored reading retains
the native String prefix test for both written operands. -/
theorem reachedDepthHeaderSites {file : OriginalFile} {ctx catalog mask model bodies} (depth mode)
    {facts p r} (read : ((reachedDepth file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx) depth).condition mode).At facts p r) :
    HeaderConditionSites file.prefixBytes ctx r.original.value.term := by
  have lengthAt : SitesAt ctx (initializerLengths file.prefixBytes ctx) := by
    intro _ _ _ source
    cases source with
    | comparison _ _ left _ _ =>
      cases left with
      | binding _ _ found _ _ _ _ _ => exact ⟨_, found⟩
  have allDepths (n : Nat) : ∀ mode, SitesAt ctx ((reachedDepth file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx) n).condition mode) := by
    induction n with
    | zero => exact fun _ _ _ _ source => False.elim source
    | succ n ih => exact fun mode {_ _ _} source => levelSites lengthAt ih mode source
  exact allDepths depth mode read

theorem reachedHeaderSites {file : OriginalFile} {ctx catalog mask model bodies} (mode)
    {facts p r} (read : ((reachedSource file ctx catalog mask model bodies (initializerLengths file.prefixBytes ctx)).condition mode).At facts p r) :
    HeaderConditionSites file.prefixBytes ctx r.original.value.term :=
  reachedDepthHeaderSites (file.prefixBytes.length + 2) mode read

end Silver.ScalarFunctions.Occurrence.Mixed
