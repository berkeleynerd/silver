module

public import Silver.ScalarCallReachedValidity
public import Silver.ScalarCallReachedInputs
public import Silver.ScalarCallReadCounts

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed
open Predicate PackageBindings
open ScalarExpression (ArrayReadMode)

structure ReachedReaders (text : Source) where
  integer : ArrayReadMode → ActiveFlow → Grammar text IntegerOperand
  condition : ArrayReadMode → ConditionGrammar text

def ReachedReaders.atFlow {file : OriginalFile} (r : ReachedReaders file.prefixBytes) (ctx : ParseContext)
    (mask : NameSpan) (model : ActiveFlow → Flow) (bodies : Bodies) (facts : ActiveFlow) : Readers file.prefixBytes :=
  ⟨fun mode => reachedInputs file ctx mask facts model bodies (r.integer mode facts) (r.condition mode), fun mode => r.integer mode facts⟩

structure ReachedReaders.Valid {file : OriginalFile} (r : ReachedReaders file.prefixBytes) (ctx : ParseContext)
    (model : ActiveFlow → Flow) (bodies : Bodies) : Prop where
  integer : ∀ mode facts, ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts → facts.path.Bounded →
    (r.integer mode facts).Original (callerAt ctx) ExpressionActual.integer
  condition : ∀ mode, (r.condition mode).Valid ctx model bodies

theorem ReachedReaders.Valid.atFlow {file : OriginalFile} {r : ReachedReaders file.prefixBytes} {ctx model bodies}
    (source : r.Valid ctx model bodies) (mask : NameSpan) {facts : ActiveFlow}
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts) (within : facts.path.Bounded) :
    (r.atFlow ctx mask model bodies facts).Original (callerAt ctx) := by
  refine ⟨?_, fun mode => source.integer mode facts compatible within⟩
  intro mode f p v start bounded input
  cases input with
  | array => exact PayloadFacts.atom rfl trivial
  | boolean _ _ _ original => exact (source.condition mode start bounded compatible within original).source
  | integer _ _ _ original _ _ _ => exact source.integer mode facts compatible within start bounded original

def ConditionGrammar.selected {text : Source} (kind : Nat → α) (options : α → ConditionGrammar text) : ConditionGrammar text where
  read := fun facts p => (options (kind p)).read facts p
  At := fun facts p r => (options (kind p)).At facts p r
  recognizes := fun bounded => (options _).recognizes bounded
  bounds := fun bounded source => (options _).bounds bounded source

def emptyReached (text : Source) : ReachedReaders text := ⟨fun _ _ => emptyGrammar text,
  fun _ => {read := fun _ _ => none, At := fun _ _ _ => False, recognizes := by simp, bounds := by simp}⟩

/-- Each recursive descent into a group, subscript or written call argument
retains its array mode and receives the flow at that original cursor. The
right operand of a Boolean chain may therefore read with different bounds. -/
noncomputable def reachedLevel (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (model : ActiveFlow → Flow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes)
    (previous : ReachedReaders file.prefixBytes) : ReachedReaders file.prefixBytes :=
  let args := fun facts => previous.atFlow ctx mask model bodies facts
  let ints := fun mode facts => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args facts) mode)
  let conds := fun mode =>
    let leaf := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode) (previous.integer .noElements) model bodies
    let primary := conditionGroups (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) (previous.condition mode)
    conditionChain <| ConditionGrammar.selected (relationKind file ctx catalog mask) fun kind => match kind with
      | .boolean => conditionComparisons (conditionFactors primary)
      | .integer => reachedScalar ctx (ints mode) model bodies
      | .string => reachedText ctx (ints mode) .string model bodies
      | .character => reachedText ctx (ints mode) .character model bodies
      | .length => lengths
  ⟨ints, conds⟩

structure ReachedContext {file : OriginalFile} (ctx : ParseContext) (model : ActiveFlow → Flow) (bodies : Bodies)
    (lengths : ConditionGrammar file.prefixBytes) : Prop where
  original : file.Valid
  names : Compose.NamesBoundsValid ctx.names
  scalars : ScalarMetadata.ContextReady ctx.scalarNames ctx.declarationCount ctx.elaborating
  join : ∀ a b, model (a.join b) = (model a).join (model b)
  refine : ModelsRefinement ctx model
  path : ∀ facts, (model facts).path = facts.path
  update : ∀ (facts : ActiveFlow) value, model {facts with path := value} = {model facts with path := value}
  length : lengths.Valid ctx model bodies

theorem reachedLevel_valid {file : OriginalFile} {ctx catalog mask model bodies lengths} {previous : ReachedReaders file.prefixBytes}
    (env : ReachedContext (file := file) ctx model bodies lengths) (prior : previous.Valid ctx model bodies) :
    (reachedLevel file ctx catalog mask model bodies lengths previous).Valid ctx model bodies := by
  let args := fun facts => previous.atFlow ctx mask model bodies facts
  let ints := fun mode facts => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args facts) mode)
  have integer (mode facts) (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
      (within : facts.path.Bounded) : (ints mode facts).Original (callerAt ctx) ExpressionActual.integer :=
    countedInteger_original (fun {p v} start bounded read => integerLevel_original (ctx := ctx) env.original (prior.atFlow mask compatible within)
      (mode := mode) (names := ctx.scalarNames) (p := p) (v := v) start bounded read)
  refine ⟨integer, ?_⟩
  intro mode
  apply conditionChain_valid env.join env.scalars
  intro p facts r started bounded compatible within source
  let inputs := fun f => (args f).input mode
  let indices := previous.integer .noElements
  let leaves := reachedFlags file ctx catalog mask mode inputs indices model bodies
  let fallback := leaves.fallback (validityPrimary file.prefixBytes ctx mask)
  let groups := conditionGroups fallback (previous.condition mode)
  let options := fun kind => match kind with
    | RelationKind.boolean => conditionComparisons (conditionFactors groups)
    | .integer => reachedScalar ctx (ints mode) model bodies
    | .string => reachedText ctx (ints mode) .string model bodies
    | .character => reachedText ctx (ints mode) .character model bodies
    | .length => lengths
  change (options (relationKind file ctx catalog mask p)).At facts p r at source
  have each (kind : RelationKind) : (options kind).Valid ctx model bodies := by
    cases kind with
    | boolean =>
      have flags : leaves.Valid ctx model bodies := reachedFlags_valid env.original
        (fun _ c w => (prior.atFlow mask c w).1 mode) (prior.integer .noElements)
      have extra : fallback.Valid ctx model bodies := ConditionGrammar.fallback_valid flags (validityPrimary_valid env.path env.update)
      have groupsValid : groups.Valid ctx model bodies := conditionGroups_valid extra (prior.condition mode)
      intro cursor flow reading first last compat path chosen
      exact conditionComparisons_valid (file := file) (factor := conditionFactors groups)
        (conditionFactors_valid groupsValid) first last compat path chosen
    | integer => exact reachedScalar_valid env.refine (integer mode)
    | string | character => exact reachedText_valid env.names (integer mode) env.path env.update
    | length => exact env.length
  exact each _ started bounded compatible within source

noncomputable def reachedDepth (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog) (mask : NameSpan)
    (model : ActiveFlow → Flow) (bodies : Bodies) (lengths : ConditionGrammar file.prefixBytes) : Nat → ReachedReaders file.prefixBytes
  | 0 => emptyReached file.prefixBytes
  | n + 1 => reachedLevel file ctx catalog mask model bodies lengths (reachedDepth file ctx catalog mask model bodies lengths n)

theorem reachedDepth_valid {file : OriginalFile} {ctx catalog mask model bodies lengths}
    (env : ReachedContext (file := file) ctx model bodies lengths) (n : Nat) :
    (reachedDepth file ctx catalog mask model bodies lengths n).Valid ctx model bodies := by
  induction n with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ impossible; contradiction
    · intro _ _ _ _ _ _ _ _ impossible; contradiction
  | succ n prior => exact reachedLevel_valid env prior

end Silver.ScalarFunctions.Occurrence.Mixed
