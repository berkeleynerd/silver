module

public import Silver.ScalarExpressionFunctionPackageConditions
public import Silver.ScalarCallReachedReaders
public import Silver.ScalarInitializerLengthRelations

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageShape
open Occurrence Occurrence.Mixed Occurrence.ReadEffects.Locality Predicate

/-- A package routine has no text bindings, so its inherited length branch
cannot succeed. Other relation forms are handled by the mixed scalar reader. -/
theorem initializer_lengths_shape {text ctx} (closed : ClosedFunctionContext ctx) :
    ConditionsShape (Initializers.initializerLengths text ctx) := by
  rintro facts p r ⟨_, _, left, _, _⟩
  cases left with
  | binding _ _ found _ _ _ _ _ =>
    simp [closed.noNames, Bindings.BindingEnvironment.get] at found

private theorem group_conditions {base nested : ConditionGrammar text}
    (leaves : ConditionsShape base) (children : ConditionsShape nested) :
    ConditionsShape (conditionGroups base nested) := by
  intro facts p r parsed
  cases parsed with
  | atom _ source => exact leaves source
  | group _ source _ => exact ⟨(children source).1, (children source).2⟩

private theorem factor_conditions {grammar : ConditionGrammar text} (shaped : ConditionsShape grammar) :
    ConditionsShape (conditionFactors grammar) := by
  intro facts p r parsed
  cases parsed with
  | primary _ source => exact shaped source
  | negated _ source => exact ⟨(shaped source).1, (shaped source).2⟩

private theorem comparison_conditions {grammar : ConditionGrammar text} (shaped : ConditionsShape grammar) :
    ConditionsShape (conditionComparisons grammar) := by
  intro facts p r parsed
  cases parsed with
  | single source _ => exact shaped source
  | compared left _ _ right =>
    exact ⟨⟨(shaped left).1, (shaped right).1⟩, entries_append (shaped left).2 (shaped right).2⟩

private theorem inherited_reached {text : Source} {ctx : ParseContext} {initials tv nv}
    (closed : ClosedFunctionContext ctx) : ConditionsShape (reachedInherited text ctx initials tv nv) := by
  rintro facts p r ⟨term, outcome, parsed, _, rfl⟩
  exact ⟨existing_condition (relation_source_scalar closed parsed), entries_nil⟩

def ReachedShape (readers : ReachedReaders text) : Prop :=
  (∀ mode facts, GrammarShape (readers.integer mode facts) integerScalar) ∧
    ∀ mode, ConditionsShape (readers.condition mode)

private theorem reached_level_shape {file : OriginalFile} {ctx catalog mask model bodies lengths previous}
    (closed : ClosedFunctionContext ctx) (empty : ctx.arrayNames = [])
    (lengthShape : ConditionsShape lengths) (prior : ReachedShape previous) :
    ReachedShape (reachedLevel file ctx catalog mask model bodies lengths previous) := by
  let args := fun facts => previous.atFlow ctx mask model bodies facts
  let integers := fun mode facts => countedInteger (integerLevel file ctx catalog mask ctx.scalarNames (args facts) mode)
  have inputs (facts mode) : InputShape ((args facts).input mode) :=
    reached_inputs empty (prior.1 mode facts) (prior.2 mode)
  have ints (mode facts) : GrammarShape (integers mode facts) integerScalar := by
    intro p r source
    exact integer_level (file := file) (catalog := catalog) (mask := mask) (names := ctx.scalarNames)
      (previous := args facts) empty (inputs facts) (fun m => prior.1 m facts) mode source.1
  refine ⟨ints, ?_⟩
  intro mode
  apply chain_reached
  let leaf := reachedFlags file ctx catalog mask mode (fun f => (args f).input mode) (previous.integer .noElements) model bodies
  let primary := conditionGroups (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) (previous.condition mode)
  have fallbackShape : ConditionsShape (leaf.fallback (validityPrimary file.prefixBytes ctx mask)) := by
    intro facts p r source
    rcases source with ordinary | ⟨_, validity⟩
    · exact flags_reached empty (fun f => inputs f mode) ordinary
    · obtain ⟨_, _, _, rfl⟩ := validity
      exact ⟨trivial, entries_nil⟩
  have primaryShape : ConditionsShape primary := by
    intro facts p r source
    exact group_conditions fallbackShape (prior.2 mode) source
  let options := fun kind => match kind with
    | RelationKind.boolean => conditionComparisons (conditionFactors primary)
    | .integer => reachedScalar ctx (integers mode) model bodies
    | .string => reachedText ctx (integers mode) .string model bodies
    | .character => reachedText ctx (integers mode) .character model bodies
    | .length => lengths
  have each (kind : RelationKind) : ConditionsShape (options kind) := by
    cases kind with
    | boolean =>
      intro facts p r source
      exact comparison_conditions (factor_conditions primaryShape) source
    | integer => exact scalars_reached (ints mode)
    | string | character => exact text_reached closed.pure
    | length => exact lengthShape
  intro facts p r parsed
  exact each (relationKind file ctx catalog mask p) parsed

/-- At every depth the package's concrete joined readers return scalar
results and scalar written actuals, including operands reached after a
short-circuit test. Header construction supplies the empty array frame. -/
theorem reached_depth_shape {file : OriginalFile} {ctx catalog mask model bodies initials tv nv}
    (closed : ClosedFunctionContext ctx) (fuel : Nat) :
    ReachedShape (reachedDepth file ctx catalog mask model bodies
      (reachedInherited file.prefixBytes ctx initials tv nv) fuel) := by
  have empty : ctx.arrayNames = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun item member => List.not_mem_nil (closed.arrayViews item member).2.2
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩
  | succ fuel previous => exact reached_level_shape closed empty (inherited_reached closed) previous

theorem reached_initializer_shape {file : OriginalFile} {ctx catalog mask model bodies}
    (closed : ClosedFunctionContext ctx) (fuel : Nat) :
    ReachedShape (reachedDepth file ctx catalog mask model bodies
      (Initializers.initializerLengths file.prefixBytes ctx) fuel) := by
  induction fuel with
  | zero => exact ⟨fun _ _ _ _ h => False.elim h, fun _ _ _ _ h => False.elim h⟩
  | succ fuel previous => exact reached_level_shape closed closed.noArrays (initializer_lengths_shape closed) previous

def reachedDeclaration (readers : ReachedReaders text) (mode : ScalarExpression.ArrayReadMode) (facts : ActiveFlow) :
    ExpressionFunctions.Readers text := atDeclaration (readers.integer mode facts) (readers.condition mode) facts

theorem reached_declaration_shape {readers : ReachedReaders text} (closed : ReachedShape readers) (mode facts) :
    ReadersShape (reachedDeclaration readers mode facts) := ⟨closed.1 mode facts, atFlow_shape (closed.2 mode)⟩

theorem reached_declaration_original {file : OriginalFile} {ctx model bodies mode facts}
    {readers : ReachedReaders file.prefixBytes} (valid : readers.Valid ctx model bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) :
    (reachedDeclaration readers mode facts).Original (callerAt ctx) :=
  ⟨valid.integer mode facts compatible within, atFlow_original (valid.condition mode) compatible within⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageShape
