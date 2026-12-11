module

public import Silver.ScalarExpressionFunctionPackageShape
public import Silver.ScalarCallReachedBooleanLeaves
public import Silver.ScalarCallReachedInputs
public import Silver.ScalarExpressionFunctionSource

@[expose] public section

namespace Silver.ScalarFunctions.ExpressionFunctions.PackageShape
open Occurrence Occurrence.Mixed Occurrence.ReadEffects.Locality Predicate

def ConditionsShape (grammar : ConditionGrammar text) : Prop :=
  ∀ {facts p value}, grammar.At facts p value → ParsedShape booleanScalar value.original

theorem inherited_conditions {text : Source} {ctx : ParseContext} {facts} (closed : ClosedFunctionContext ctx)
    (tv : Compose.Expressions.ValidText text) (nv : Compose.Expressions.ValidNames text ctx.names) (stage : ConditionStage) :
    GrammarShape (inheritedConditions stage text ctx facts tv nv) booleanScalar := by
  rintro p v ⟨condition, result, source, _, rfl⟩
  refine ⟨existing_condition (validityAllowed := ctx.procedureEffects) ?_, entries_nil⟩
  cases stage with
  | primary => exact primary_source_scalar closed source
  | relation => exact relation_source_scalar closed source

private theorem flag_shape {text ctx p cond after} (source : BooleanAtomAt text ctx p cond after) :
    conditionScalar cond := by
  cases source <;> trivial

theorem flags_shape {file : OriginalFile} {ctx catalog mask facts mode args indices}
    (empty : ctx.arrayNames = []) (inputs : InputShape args) :
    GrammarShape (flagLeaves file ctx catalog mask facts mode args indices) booleanScalar := by
  intro p r source
  change (flagGrammar _ _ _ _ _ _ _ _ (flagKind file ctx catalog mask p)).At _ _ at source
  cases choice : flagKind file ctx catalog mask p <;> rw [choice] at source
  · contradiction
  · obtain ⟨cond, _, original, rfl⟩ := source
    exact ⟨flag_shape original, entries_nil⟩
  · exact elements_shape (component := booleanComponent) (shape := booleanScalar) (tab := ctx.arrayTable)
      empty (fun h => False.elim h) source
  · obtain ⟨call, original, rfl⟩ := source
    exact ⟨trivial, call_entries original inputs⟩

theorem flags_reached {file : OriginalFile} {ctx catalog mask mode args indices model bodies}
    (empty : ctx.arrayNames = []) (inputs : ∀ f, InputShape (args f)) :
    ConditionsShape (reachedFlags file ctx catalog mask mode args indices model bodies) :=
  fun source => flags_shape empty (inputs _) source.1

theorem boolean_factors {grammar : Grammar text BooleanOperand} (head : GrammarShape grammar booleanScalar) :
    GrammarShape (booleanFactors grammar) booleanScalar := by
  intro p v source
  cases source with
  | primary _ inner => exact head inner
  | negated _ inner => exact ⟨(head inner).1, (head inner).2⟩

theorem comparison_shape {g : Grammar text α} {policy : RelationPolicy α} {shape : α → Prop}
    (operand : GrammarShape g shape)
    (single : ∀ wrap, policy.single = some wrap → ∀ term, shape term → booleanScalar (wrap term))
    (compare : ∀ op make, policy.compare op = some make → ∀ a b, shape a → shape b → booleanScalar (make a b)) :
    GrammarShape (relations g policy) booleanScalar := by
  intro p v source
  cases source with
  | single parsed _ selected =>
    exact ⟨single _ selected _ (operand parsed).1, (operand parsed).2⟩
  | compared left _ selected right =>
    exact ⟨compare _ _ selected _ _ (operand left).1 (operand right).1, entries_append (operand left).2 (operand right).2⟩

theorem integers_compared {g : Grammar text IntegerOperand} (ints : GrammarShape g integerScalar) :
    GrammarShape (relations g integerRelation) booleanScalar := by
  refine comparison_shape ints (fun _ impossible => by contradiction) ?_
  intro op make selected l r first second
  cases selected
  exact ⟨first, second⟩

theorem flags_compared {g : Grammar text BooleanOperand} (flags : GrammarShape g booleanScalar) :
    GrammarShape (relations g booleanRelation) booleanScalar := by
  refine comparison_shape flags ?_ ?_
  · intro wrap selected term shaped
    cases selected
    exact shaped
  · intro op make selected l r first second
    cases op <;> cases selected <;> exact ⟨first, second⟩

theorem scalars_reached {ctx : ParseContext} {ints : ActiveFlow → Grammar text IntegerOperand} {model bodies}
    (shaped : ∀ facts, GrammarShape (ints facts) integerScalar) :
    ConditionsShape (reachedScalar ctx ints model bodies) :=
  fun source => integers_compared (shaped _) source.1

theorem text_reached {ctx : ParseContext} {ints : ActiveFlow → Grammar text IntegerOperand} {kind model bodies}
    (pure : ctx.pure = true) : ConditionsShape (reachedText ctx ints kind model bodies) := by
  intro f p v source
  exact Bool.noConfusion (pure.symm.trans source.1)

theorem chain_reached {g : ConditionGrammar text} (shaped : ConditionsShape g) :
    ConditionsShape (conditionChain g) := by
  rintro f p v ⟨head, parsed, tail⟩
  have first := shaped parsed
  clear parsed
  generalize (none : Option ChainKind) = previous at tail
  induction tail with
  | stop => exact first
  | @next _ l _ op r _ _ _ rhs _ _ ih =>
    have right := shaped rhs
    apply ih
    refine ⟨?_, entries_append first.2 right.2⟩
    cases op <;> exact ⟨first.1, right.1⟩

theorem reached_inputs {file : OriginalFile} {ctx mask f model bodies ints conds}
    (empty : ctx.arrayNames = []) (integers : GrammarShape ints integerScalar) (conditions : ConditionsShape conds) :
    InputShape (reachedInputs file ctx mask f model bodies ints conds) := by
  intro formal p v source
  cases source with
  | array _ _ original => exact (List.not_mem_nil (empty ▸ original.member)).elim
  | integer _ _ _ parse _ _ _ => exact integers parse
  | boolean _ _ _ parse => exact conditions parse

/-- A declaration reads one Boolean return at its entry flow. The reached
condition reader retains the complete physical outcomes alongside the same
original operand returned by the expression-function grammar. -/
def atFlow (grammar : ConditionGrammar text) (facts : ActiveFlow) : Grammar text BooleanOperand where
  read := fun p => (grammar.read facts p).map ConditionReading.original
  At := fun p v => ∃ reached, grammar.At facts p reached ∧ reached.original = v
  recognizes := by
    intro p v bounded
    simp only [Option.map_eq_some_iff, grammar.recognizes bounded]
  bounds := by
    rintro p v bounded ⟨reached, parsed, rfl⟩
    exact grammar.bounds bounded parsed

theorem atFlow_shape {g : ConditionGrammar text} {f} (safe : ConditionsShape g) :
    GrammarShape (atFlow g f) booleanScalar := by
  rintro p v ⟨reached, parsed, rfl⟩
  exact safe parsed

theorem atFlow_original {file : OriginalFile} {g : ConditionGrammar file.prefixBytes} {ctx model bodies facts}
    (valid : g.Valid ctx model bodies)
    (compatible : ScalarMetadata.OverlayCompatible ctx.scalarNames ctx.declarationCount facts)
    (within : facts.path.Bounded) : (atFlow g facts).Original (callerAt ctx) ExpressionActual.boolean := by
  rintro p v start finish ⟨reached, parsed, rfl⟩
  exact (valid start finish compatible within parsed).source

def ReadersShape (readers : ExpressionFunctions.Readers text) : Prop :=
  GrammarShape readers.integer integerScalar ∧ GrammarShape readers.boolean booleanScalar

theorem result_shape {file : OriginalFile} {readers : ExpressionFunctions.Readers file.prefixBytes} {caller p result}
    (shaped : ReadersShape readers) (source : Result.OriginalAt readers caller p result) :
    Input result.originalInput.value := by
  cases result with
  | integer checked => exact shaped.1 source.1
  | boolean checked => exact shaped.2 source.1

/-- The expression-function reader can use the source-sized integer grammar
and its reached Boolean grammar at this declaration's entry flow. -/
def atDeclaration (integers : Grammar text IntegerOperand) (conditions : ConditionGrammar text) (facts : ActiveFlow) :
    ExpressionFunctions.Readers text := ⟨integers, atFlow conditions facts⟩

theorem declaration_shape {file : OriginalFile} {ctx catalog mask names base conditions facts mode}
    (empty : ctx.arrayNames = []) (inputs : ∀ mode, InputShape (base mode))
    (flags : ConditionsShape conditions) :
    ReadersShape (atDeclaration ((sourceReaders file ctx catalog mask names base).integer mode) conditions facts) :=
  ⟨(depth_shape empty inputs (file.prefixBytes.length + 2)).2 mode, atFlow_shape flags⟩

end Silver.ScalarFunctions.ExpressionFunctions.PackageShape
