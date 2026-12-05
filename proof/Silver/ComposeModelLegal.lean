module

public import Silver.ComposeModelCalls
public import Silver.ComposeEvaluation
public import Silver.ComposeSubtypeLookupLegal

@[expose] public section

/-! The concrete composed recognizer executes lexical calls only in the domains
already justified for those primitives. This supplies the legality component of
the model interpretation witness without changing its domains. -/

namespace Silver.Compose.Expressions

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
attribute [local irreducible] ScalarExpression.ArrayGrammar.read scalarConstraintAt

private theorem lexical_cursor {text : Source} (valid : ValidText text)
    {position : Nat} (bound : ValidCursor text position) (nonzero : position ≠ 0) :
    LexicalCursor text position :=
  ⟨valid.1, valid.2, by omega, bound⟩

private theorem lexical_trivia {text : Source} (valid : ValidText text)
    {position : Nat} (bound : ValidCursor text position) (nonzero : position ≠ 0) :
    LexicalCursor text (modelCalls.primitive.trivia text position) := by
  have bounds := Cursor.triviaPosition_bounds text position (by omega) bound
  exact ⟨valid.1, valid.2, by dsimp +instances [modelCalls, modelPrimitives]; omega,
    bounds.2⟩

private theorem lexical_name {text : Source} (valid : ValidText text)
    {first after : Nat} (name : ValidName text first after) : LexicalName text first after :=
  ⟨valid.1, valid.2, name.1, name.2⟩

private theorem token_spelling (token : ShellToken) (valid : ValidToken token) :
    0 < (spelling token).toList.length ∧ (spelling token).toList.length ≤ 16 := by
  have checked : ∀ token ∈ allTokens,
      0 < (spelling token).toList.length ∧ (spelling token).toList.length ≤ 16 := by
    decide +kernel
  exact checked token valid

private theorem fixed_legal (text : Source) (valid : ValidText text)
    (position : Nat) (token : ShellToken) (bound : ValidCursor text position)
    (tokenValid : ValidToken token) :
    fixedBody.Legal modelCalls (Context.locals {text,position,token}) := by
  dsimp +instances only [fixedBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Context.locals] <;> simp +instances
  intro nonzero
  exact ⟨⟨lexical_cursor valid bound nonzero, lexical_trivia valid bound nonzero,
    token_spelling token tokenValid⟩, fun _ => lexical_cursor valid bound nonzero⟩

private theorem model_legal_callAfter : ∀ text, ValidText text → ∀ names position operation scalarNames arrays subtypeHidden booleans contextFirst packageFirst packageAfter,
    NativeNames text names → ScalarExpression.ValidEnvironment text scalarNames →
    ArrayBindings.ValidTable text arrays → BooleanBindings.ValidEnvironment text booleans → ValidCursor text position → Names.ValidContext text contextFirst packageFirst packageAfter →
    callAfterBody.Legal modelCalls (Context.locals {text,contextFirst,packageFirst,packageAfter,scalarNames,arrays,names,position,operation,subtypeHidden,booleans}) := by
  intros
  dsimp +instances only [callAfterBody, lookupArrayType, Expr.Legal, Function.isLexical] <;> simp +instances

private theorem model_legal_skip : ∀ text, ValidText text → ∀ position,
    ValidCursor text position →
    skipBody.Legal modelCalls (Context.locals {text,position}) := by
  intro text valid position bound
  dsimp +instances only [skipBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Context.locals] <;> simp +instances
  exact lexical_cursor valid bound

private theorem model_legal_name : ∀ text, ValidText text → ∀ position,
    ValidCursor text position →
    nameBody.Legal modelCalls (Context.locals {text,position}) := by
  intro text valid position bound
  dsimp +instances only [nameBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Context.locals] <;> simp +instances
  exact lexical_cursor valid bound

private theorem model_legal_fixed : ∀ text, ValidText text → ∀ position token,
    ValidCursor text position → ValidToken token →
    fixedBody.Legal modelCalls (Context.locals {text,position,token}) := by
  exact fixed_legal

private theorem model_legal_take : ∀ text, ValidText text → ∀ position token,
    ValidCursor text position → ValidToken token →
    fixedBody.Legal modelCalls (Context.locals {text,position,token}) := by
  exact fixed_legal

private theorem model_legal_lookupFrom : ∀ text, ValidText text → ∀ names first after index,
    NativeNames text names → ValidName text first after → 1 ≤ index → index ≤ names.length + 1 →
    lookupFromBody.Legal modelCalls (Context.locals {text,names,first,after,index}) := by
  intro text valid names first after index namesValid nameValid positive _
  dsimp +instances only [lookupFromBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Field.get] <;> simp +instances
  intro bound
  have member : ((names.get index).getD {}) ∈ names := by
    have nonzero : index ≠ 0 := by omega
    have below : index - 1 < names.length := by omega
    simp +instances [Bindings.BindingEnvironment.get, nonzero, List.getElem?_eq_getElem below]
  exact ⟨lexical_name valid (namesValid.base.2 _ member).1, lexical_name valid nameValid⟩

private theorem model_legal_lookup : ∀ text, ValidText text → ∀ names first after,
    NativeNames text names → ValidCursor text first → ValidCursor text after →
    lookupBody.Legal modelCalls (Context.locals {text,names,first,after}) := by
  intros
  dsimp +instances only [lookupBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals] <;> simp +instances

private theorem model_legal_literal : ∀ text, ValidText text → ∀ position,
    ValidCursor text position →
    literalBody.Legal modelCalls (Context.locals {text,position}) := by
  intro text valid position _
  dsimp +instances only [literalBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Context.locals] <;> simp +instances
  constructor
  · intro _ inside _
    exact ⟨valid.1, valid.2, Nat.succ_pos _, Nat.add_le_add_right inside 1⟩
  · intro _ inside _ _
    exact ⟨valid.1, valid.2, Nat.succ_pos _, Nat.add_le_add_right inside 1⟩

private theorem model_legal_image : ∀ text, ValidText text → ∀ position names scalarNames integerHidden arrays initials elaborating,
    ValidCursor text position → NativeNames text names → ScalarExpression.ValidEnvironment text scalarNames →
    ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials →
    imageBody.Legal modelCalls (Context.locals {text,scalarNames,integerHidden,arrays,initials,elaborating,position,names}) := by
  intros
  dsimp +instances only [imageBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_value : ∀ text, ValidText text → ∀ position names scalarNames integerHidden arrays initials elaborating contextFirst,
    ValidCursor text position → NativeNames text names → ScalarExpression.ValidEnvironment text scalarNames →
    ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials → 1 ≤ contextFirst → ValidCursor text contextFirst →
    valueBody.Legal modelCalls (Context.locals {text,scalarNames,integerHidden,arrays,initials,elaborating,contextFirst,position,names}) := by
  intros
  dsimp +instances only [valueBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_newName : ∀ text, ValidText text → ∀ state first after arguments,
    NativeState .basic text state → ValidCursor text first → ValidCursor text after →
    newNameBody.Legal modelCalls (Context.locals {text,state,first,after,arguments}) := by
  intro text valid state first after arguments stateValid _ afterBound
  have package := stateValid.valid.unit.2.2
  dsimp +instances only [newNameBody, lookupArrayType, Expr.Legal, Expr.eval, Function.isLexical, Context.locals, Field.get] <;> simp +instances
  simp_all only [LexicalName, Names.ValidNameState, ValidText, ValidCursor]
  simp only [true_and, and_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro nonzero _
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero nonzero)
  · intro nonzero _ _ packageNonzero
    have present := package.resolve_left (fun absent => packageNonzero absent.1)
    exact ⟨⟨Nat.succ_le_of_lt present.1, present.2⟩,
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero nonzero)⟩
  · intro nonzero _ _ _ _
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero nonzero)

private theorem model_legal_addBinding : ∀ text, ValidText text → ∀ state first after (value : BindingValue) mutable following,
    NativeState .basic text state → ValidCursor text first → ValidCursor text after → NativeValue text value.toValueResult → ValidCursor text following → state.names.length < maxBindings →
    fixedBoundsValid value.staticLength value.dynamicSeen false value.firstIndex.lower
      value.lastIndex.lower (state.names.length + 1) = true →
    addBindingBody.Legal modelCalls (Context.locals {text,state,first,after,bindingValue := value,mutable,following}) := by
  intros
  dsimp +instances only [addBindingBody, Expr.Legal] <;> simp +instances

private theorem model_legal_stringDeclaration : ∀ text, ValidText text → ∀ state arguments,
    NativeState .basic text state → ∀ reads : ScalarReadEffects.ReadEffect,
    stringDeclarationBody.Legal (modelCalls.declarationReaders reads) (Context.locals {text,state,arguments}) := by
  intro text _ state arguments _ reads
  generalize modelCalls.declarationReaders reads = calls
  generalize Context.locals _ = locals
  dsimp +instances only [stringDeclarationBody, lookupArrayType, Expr.Legal, Function.isLexical]
  simp only [and_self, implies_true, ite_self]

private theorem model_legal_scalarConstraint : ∀ text, ValidText text → ∀ position scalarNames baseBounds arrays,
    ValidCursor text position → ScalarExpression.ValidEnvironment text scalarNames →
    baseBounds.Bounded → ArrayBindings.ValidTable text arrays →
    scalarConstraintBody.Legal modelCalls (Context.locals {text,position,scalarNames,baseBounds,arrays}) := by
  intros
  generalize modelCalls = calls
  generalize Context.locals _ = locals
  dsimp +instances only [scalarConstraintBody, lookupArrayType, Expr.Legal, Function.isLexical]
  simp only [and_self, implies_true, ite_self]

private theorem model_legal_scalarType : ∀ text, ValidText text → ∀ state position,
    NativeState .basic text state → ValidCursor text position →
    scalarTypeBody.Legal modelCalls (Context.locals {text,state,position}) := by
  intros
  generalize modelCalls = calls
  generalize Context.locals _ = locals
  dsimp +instances only [scalarTypeBody, withFunctionTypeHiding, lookupArrayType, Expr.Legal, Function.isLexical]
  repeat' first | constructor | intro _ | split

private theorem model_legal_subtypeDeclaration : ∀ text, ValidText text → ∀ state arguments,
    NativeState .basic text state →
    subtypeDeclarationBody.Legal modelCalls (Context.locals {text,state,arguments}) := by
  intros
  generalize modelCalls = calls
  generalize Context.locals _ = locals
  dsimp +instances only [subtypeDeclarationBody, withFunctionTypeHiding, lookupArrayType, Expr.Legal, Function.isLexical]
  repeat' first | constructor | intro _ | split

private theorem model_legal_scalarDeclaration : ∀ text, ValidText text → ∀ state arguments,
    NativeState .basic text state →
    scalarDeclarationBody.Legal modelCalls (Context.locals {text,state,arguments}) := by
  intros
  generalize modelCalls = calls
  generalize Context.locals _ = locals
  dsimp +instances only [scalarDeclarationBody, lookupArrayType, Expr.Legal, Function.isLexical]
  simp only [and_self, implies_true, ite_self]

private theorem model_legal_declaration : ∀ text, ValidText text → ∀ state arguments,
    NativeState .basic text state →
    declarationBody.Legal modelCalls (Context.locals {text,state,arguments}) := by
  intros
  dsimp +instances only [declarationBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_argument : ∀ text, ValidText text → ∀ state,
    NativeState .basic text state →
    argumentBody.Legal modelCalls (Context.locals {text,state}) := by
  intros
  generalize modelCalls = calls
  generalize Context.locals _ = locals
  dsimp +instances only [argumentBody, lookupArrayType, Expr.Legal, Function.isLexical, Expr.hasExplicitNoReads]
  simp only [and_self, implies_true, ite_self]

private theorem model_legal_declarations : ∀ text, ValidText text → ∀ state arguments,
    NativeState .basic text state →
    declarationsBody.Legal modelCalls (Context.locals {text,state,arguments}) := by
  intros
  dsimp +instances only [declarationsBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Field.get] <;> simp +instances

private theorem model_legal_expressionStep : ∀ text, ValidText text → ∀ names scan scalarNames integerHidden arrays initials elaborating contextFirst,
    NativeNames text names → ScalarExpression.ValidEnvironment text scalarNames →
    ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials → 1 ≤ contextFirst → ValidCursor text contextFirst → NativeScan text scan →
    expressionStepBody.Legal modelCalls (Context.locals {text,scalarNames,integerHidden,arrays,initials,elaborating,contextFirst,names,scan}) := by
  intros
  dsimp +instances only [expressionStepBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_tail : ∀ text, ValidText text → ∀ names scan scalarNames integerHidden arrays initials elaborating contextFirst,
    NativeNames text names → ScalarExpression.ValidEnvironment text scalarNames →
    ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials → 1 ≤ contextFirst → ValidCursor text contextFirst → NativeScan text scan →
    tailBody.Legal modelCalls (Context.locals {text,scalarNames,integerHidden,arrays,initials,elaborating,contextFirst,names,scan}) := by
  intros
  dsimp +instances only [tailBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_fits : ∀ text, ValidText text → ∀ result capacity,
    NativeResult text result → capacity ≤ maxSourceLength →
    fitsBody.Legal modelCalls (Context.locals {text,result,capacity}) := by
  intros
  dsimp +instances only [fitsBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Context.locals, Field.get] <;> simp +instances

private theorem model_legal_comparison : ∀ text, ValidText text → ∀ state,
    NativeState .basic text state →
    comparisonBody.Legal modelCalls (Context.locals {text,state}) := by
  intros
  dsimp +instances only [comparisonBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_expression : ∀ text, ValidText text → ∀ position names scalarNames integerHidden arrays initials elaborating contextFirst,
    ValidCursor text position → NativeNames text names → ScalarExpression.ValidEnvironment text scalarNames →
    ArrayBindings.ValidTable text arrays → ArrayBindings.ValidInitials initials → 1 ≤ contextFirst → ValidCursor text contextFirst →
    expressionBody.Legal modelCalls (Context.locals {text,scalarNames,integerHidden,arrays,initials,elaborating,contextFirst,position,names}) := by
  intros
  dsimp +instances only [expressionBody, lookupArrayType, Expr.Legal, Function.isLexical] <;> simp +instances

private theorem model_legal_target : ∀ text, ValidText text → ∀ state sameTarget,
    NativeState .basic text state →
    targetBody.Legal modelCalls (Context.locals {text,state,sameTarget}) := by
  intros
  dsimp +instances only [targetBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_dynamic : ∀ text, ValidText text → ∀ state,
    NativeState .basic text state →
    dynamicBody.Legal modelCalls (Context.locals {text,state}) := by
  intro text valid state stateValid
  dsimp +instances only [dynamicBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get, Calls.get, modelCalls, modelPrimitives] <;> simp +instances
  intro firstNonzero afterNonzero dynamicNonzero
  have firstPositive : 0 < skipAt text state.position := Nat.pos_of_ne_zero firstNonzero
  have afterBounds := Named.identifierEnd_bounds text (skipAt text state.position)
    (by simpa [nameAfter, firstNonzero] using afterNonzero)
  have dynamicValid := stateValid.valid.2.2.1
  rcases dynamicValid with absent | present
  · exact False.elim (dynamicNonzero absent.1)
  · exact ⟨lexical_name valid present,
      ⟨valid.1, valid.2, firstPositive,
        by simpa [nameAfter, firstNonzero] using afterBounds⟩⟩

private theorem model_legal_assignmentValue : ∀ text, ValidText text → ∀ state,
    NativeState .basic text state →
    assignmentBody.Legal modelCalls (Context.locals {text,state}) := by
  intros
  dsimp +instances only [assignmentBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_output : ∀ text, ValidText text → ∀ state,
    NativeState .basic text state →
    outputBody.Legal modelCalls (Context.locals {text,state}) := by
  intros
  dsimp +instances only [outputBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_capacity : ∀ text, ValidText text → ∀ state,
    NativeState .basic text state →
    capacityBody.Legal modelCalls (Context.locals {text,state}) := by
  intro text valid state stateValid
  dsimp +instances only [capacityBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Context.locals, Field.get] <;> simp +instances
  intro nonzero
  have domains := And.intro (lexical_cursor valid stateValid.valid.1 nonzero)
    (lexical_trivia valid stateValid.valid.1 nonzero)
  exact ⟨domains, fun _ => domains⟩

private theorem model_legal_step : ∀ text, ValidText text → ∀ form token state,
    ValidToken token → ValidState text state →
    stepBody.Legal modelCalls (Context.locals {text,form,token,state}) := by
  intros
  dsimp +instances only [stepBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Field.get] <;> simp +instances

private theorem model_legal_suffix : ∀ text, ValidText text → ∀ form nextToken state,
    ValidState text state → 1 ≤ nextToken → nextToken ≤ form.tokens.length + 1 →
    suffixBody.Legal modelCalls (Context.locals {text,form,nextToken,state}) := by
  intro text valid form nextToken state stateValid _ _
  dsimp +instances only [suffixBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Field.get] <;> simp +instances
  intro nonzero _
  exact lexical_cursor valid stateValid.1 nonzero

private theorem model_legal_workTail : ∀ text, ValidText text → ∀ position remaining,
    ValidCursor text position → remaining ≤ maxConcatenations →
    workTailBody.Legal modelCalls (Context.locals {text,position,remaining}) := by
  intros
  dsimp +instances only [workTailBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals, Locals.set, Field.get] <;> simp +instances

private theorem model_legal_workBudget : ∀ text, ValidText text →
    workBudgetBody.Legal modelCalls (Context.locals {text}) := by
  intros
  dsimp +instances only [workBudgetBody, lookupArrayType, Expr.Legal, Function.isLexical] <;> simp +instances

private theorem model_legal_formMember : ∀ text form, formBody.Legal modelCalls (Context.locals {text,form}) := by
  intro text form
  dsimp +instances only [formBody, lookupArrayType, Expr.Legal, lookupArrayType, Expr.eval, Function.isLexical, Context.locals] <;> simp +instances
  constructor <;> intro _ bounded <;> intros <;> exact bounded

private theorem model_legal_member : ∀ text, memberBody.Legal modelCalls (Context.locals {text}) := by
  intros
  dsimp +instances only [memberBody, Expr.Legal] <;> simp +instances

private theorem model_legal_arguments : ∀ text, argumentsBody.Legal modelCalls (Context.locals {text}) := by
  intros
  dsimp +instances only [argumentsBody, Expr.Legal] <;> simp +instances

private theorem model_legal_assignment : ∀ text, assignmentSelectorBody.Legal modelCalls (Context.locals {text}) := by
  intros
  dsimp +instances only [assignmentSelectorBody, Expr.Legal] <;> simp +instances

theorem model_legal : LegalBodies modelCalls where
  callAfter := model_legal_callAfter
  skip := model_legal_skip
  name := model_legal_name
  fixed := model_legal_fixed
  take := model_legal_take
  lookupFrom := model_legal_lookupFrom
  lookup := model_legal_lookup
  literal := model_legal_literal
  image := model_legal_image
  value := model_legal_value
  newName := model_legal_newName
  addBinding := model_legal_addBinding
  stringDeclaration := model_legal_stringDeclaration
  scalarConstraint := model_legal_scalarConstraint
  subtypeLookupModel := model_legal_subtypeLookupModel
  scalarType := model_legal_scalarType
  subtypeDeclaration := model_legal_subtypeDeclaration
  scalarDeclaration := model_legal_scalarDeclaration
  declaration := model_legal_declaration
  argument := model_legal_argument
  declarations := model_legal_declarations
  expressionStep := model_legal_expressionStep
  tail := model_legal_tail
  fits := model_legal_fits
  comparison := model_legal_comparison
  expression := model_legal_expression
  target := model_legal_target
  dynamic := model_legal_dynamic
  assignmentValue := model_legal_assignmentValue
  output := model_legal_output
  capacity := model_legal_capacity
  step := model_legal_step
  suffix := model_legal_suffix
  workTail := model_legal_workTail
  workBudget := model_legal_workBudget
  formMember := model_legal_formMember
  member := model_legal_member
  arguments := model_legal_arguments
  assignment := model_legal_assignment

end Silver.Compose.Expressions
