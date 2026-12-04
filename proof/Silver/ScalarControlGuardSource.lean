module

public import Silver.ScalarControlGuardBranches

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
open Compose Predicate Packages ApplicationPackageEffects

/-- Each possible Integer refinement comes from a resolvable source name.
The length alternative uses the inherited relation reader on its actual input. -/
def HiddenTargets (slot : Nat) (g : ConditionGrammar text) : Prop :=
  ∀ {facts p r}, g.At facts p r → ExcludesTarget slot r.original.value.term

theorem inherited_targets {text ctx initials tv nv slot}
    (row : OriginalRow ctx (.integer slot)) (missing : ¬OriginalLookup text ctx (.integer slot)) :
    HiddenTargets slot (reachedInherited text ctx initials tv nv) := by
  rintro facts p r ⟨condition, result, parsed, _, rfl⟩ read
  exact missing (relation_source_original_lookup parsed row read)

theorem length_compare_targets {g : ConditionGrammar text} (slot : Nat)
    (source : ∀ {facts p r}, g.At facts p r → ∃ op left right, r.original.value.term = .existing (.lengthCompare op left right)) :
    HiddenTargets slot g := by
  intro facts p r parsed
  obtain ⟨_, _, _, term⟩ := source parsed
  rw [term]
  simp [ExcludesTarget, conditionReads]

private theorem flag_targets {file : OriginalFile} {ctx catalog mask mode args indices model bodies slot} :
    HiddenTargets slot (reachedFlags file ctx catalog mask mode args indices model bodies) := by
  intro facts p r source
  generalize termEq : r.original.value.term = term
  have shape := termEq ▸ flagLeaves_shape source.1
  cases shape with
  | literal | name => simp [ExcludesTarget, conditionReads]
  | call | element => trivial

private theorem boolean_targets {leaf nested : ConditionGrammar text} {slot}
    (flags : HiddenTargets slot leaf) (children : HiddenTargets slot nested) :
    HiddenTargets slot (conditionComparisons (conditionFactors (conditionGroups leaf nested))) := by
  intro facts p r source
  cases source with
  | compared => trivial
  | single factor _ =>
    cases factor with
    | primary _ group | negated _ group =>
      cases group with
      | atom _ selected =>
        have excluded := flags selected
        exact excluded
      | group _ selected _ =>
        have excluded := children selected
        exact excluded

private theorem integer_targets {file : OriginalFile} {ctx catalog mask mode model bodies slot}
    (args : ActiveFlow → Readers file.prefixBytes)
    (row : OriginalRow ctx (.integer slot)) (missing : ¬OriginalLookup file.prefixBytes ctx (.integer slot)) :
    HiddenTargets slot (reachedScalar ctx
      (fun f => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args f) mode)) model bodies) := by
  rintro facts p ⟨parsed, yes, no⟩ ⟨original, _⟩
  cases original with
  | single _ _ impossible => contradiction
  | compared left _ compare right =>
    cases compare
    exact ⟨fun name => missing (bare_original row left.1 name), fun name => missing (bare_original row right.1 name)⟩

private theorem text_targets {ctx : ParseContext} {integers : ActiveFlow → Grammar text IntegerOperand} {kind model bodies slot} :
    HiddenTargets slot (reachedText ctx integers kind model bodies) := by
  intro facts p r source
  obtain ⟨_, _, rel, _, _, term, _⟩ := source
  rw [term]
  trivial

private theorem chain_targets {g : ConditionGrammar text} {slot} (terms : HiddenTargets slot g) :
    HiddenTargets slot (conditionChain g) := by
  rintro f p v ⟨head, parsed, tail⟩
  have first := terms parsed
  clear parsed
  generalize (none : Option ChainKind) = previous at tail
  induction tail with
  | stop => exact first
  | @next _ l _ op r _ _ _ rhs _ _ ih =>
    apply ih
    cases op <;> first | exact ⟨first, terms rhs⟩ | trivial

private theorem level_targets {file : OriginalFile} {ctx catalog mask model bodies lengths prior slot}
    (row : OriginalRow ctx (.integer slot)) (missing : ¬OriginalLookup file.prefixBytes ctx (.integer slot))
    (lengthsAt : HiddenTargets slot lengths) (nested : ∀ mode, HiddenTargets slot (prior.condition mode)) (mode) :
    HiddenTargets slot ((reachedLevel file ctx catalog mask model bodies lengths prior).condition mode) := by
  apply chain_targets
  let args := fun f => prior.atFlow ctx mask model bodies f
  let ints := fun f => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args f) mode)
  let leaf := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode)
    (prior.integer .noElements) model bodies
  let prim := conditionGroups (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) (prior.condition mode)
  have heads : HiddenTargets slot (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) := by
    intro facts p r source
    rcases source with ordinary | ⟨_, _, _, _, rfl⟩
    · exact flag_targets ordinary
    · simp [ExcludesTarget, validityReading, inheritedCondition, conditionReads]
  let alternatives := fun kind => match kind with
    | RelationKind.boolean => conditionComparisons (conditionFactors prim)
    | .integer => reachedScalar ctx ints model bodies
    | .string => reachedText ctx ints .string model bodies
    | .character => reachedText ctx ints .character model bodies
    | .length => lengths
  have each (kind : RelationKind) : HiddenTargets slot (alternatives kind) := by
    cases kind with
    | boolean => exact boolean_targets heads (nested mode)
    | integer => exact integer_targets args row missing
    | string | character => exact text_targets
    | length => exact lengthsAt
  intro facts p r source
  exact each (relationKind file ctx catalog mask p) source

theorem reached_targets {file : OriginalFile} {ctx catalog mask model bodies lengths slot}
    (row : OriginalRow ctx (.integer slot)) (missing : ¬OriginalLookup file.prefixBytes ctx (.integer slot))
    (lengthsAt : HiddenTargets slot lengths) (mode) :
    HiddenTargets slot ((reachedSource file ctx catalog mask model bodies lengths).condition mode) := by
  suffices allDepths : ∀ depth mode,
      HiddenTargets slot ((reachedDepth file ctx catalog mask model bodies lengths depth).condition mode) from
    fun {facts p r} source => allDepths (file.prefixBytes.length + 2) mode source
  intro depth
  induction depth with
  | zero => exact fun _ _ _ _ h => False.elim h
  | succ _ previous => exact fun mode {_ _ _} source => level_targets row missing lengthsAt previous mode source

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.Application
