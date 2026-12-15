module

public import Silver.ScalarCallConditionNativeChain
public import Silver.ScalarCallNativeRepresentation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Workers
open Predicate ScalarReadEffects Silver.SourceBridge
open ConditionNative

inductive Stage | primary | booleanFactor | booleanRelation | relation | condition
  deriving DecidableEq

def Stage.procedure : Stage → String
  | .primary => "read_primary_into"
  | .booleanFactor => "read_boolean_factor_into"
  | .booleanRelation => "read_boolean_relation_into"
  | .relation => "read_relation_into"
  | .condition => "read_condition_into"

def Stage.model : Stage → String
  | .primary => "primary_model"
  | .booleanFactor => "boolean_factor_model"
  | .booleanRelation => "boolean_relation_model"
  | .relation => "relation_model"
  | .condition => "condition_model"

def Stage.rank : Stage → String
  | .primary => "36" | .booleanFactor => "37" | .booleanRelation => "38" | .relation => "39" | .condition => "42"

def Stage.rhs (s : Stage) : List String :=
  [s.model] ++ expectedTokens "(Text, Context, Position, Facts," ++
    (match s with | .booleanFactor | .booleanRelation => [] | _ => ["initials", "=>"]) ++
    expectedTokens "Initials, Catalog => Catalog, Policy => Policy)"

def header := expectedTokens "(Text : String; Context : Body_Context; Position : Literal_Position; Facts : Scalar_Flow; Result : out Condition_Result;" ++
  expectedTokens "Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)"

def catalogPre := expectedTokens "and then Valid_Context (Text, Context) and then Valid_Function_Catalog (Text, Catalog)" ++
  expectedTokens "and then Valid_Name_State (Text, Policy.Mask.First, Policy.Mask.After)"

def inputPre := expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Position <= Text'Last + 1" ++
  catalogPre ++ expectedTokens "and then Valid_Flow (Context, Facts) and then Result.Count = Facts.Count"

def Stage.specification (s : Stage) : List String :=
  header ++ inputPre ++ expectedTokens ", Post => (Runtime => Valid_Condition (Context, Result) and then (Result.After = 0 or else Result.After in Position + 1 .. Text'Last + 1)," ++
    expectedTokens "Static => Result =" ++ s.rhs ++
    expectedTokens "and then Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads)), Subprogram_Variant => (Decreases => (Text'Last + 1) - Position, Decreases =>" ++ [s.rank, ")"]

def chainHeader := expectedTokens "(Text : String; Context : Body_Context; Result : in out Condition_Result; Incoming : Scalar_Flow;" ++
  expectedTokens "Initials : Array_Bindings.Element_Array := Array_Bindings.Empty_Values; Original_Start : Literal_Position;" ++
  expectedTokens "Catalog : Function_Catalog := No_Functions; Policy : Input_Policy := Ordinary_Input)"

def chainRhs := expectedTokens "Condition_Tail (Text, Context, Result'Old, Short_And, False, Initials => Initials, Incoming => Incoming," ++
  expectedTokens "Original_Start => Original_Start, Catalog => Catalog, Policy => Policy)"

def chainSpec := chainHeader ++ expectedTokens "with Global => null, Pre => Text'First = 1 and then Text'Length in 1 .. Max_Source_Length and then Result.After in 1 .. Text'Last + 1" ++
  catalogPre ++ expectedTokens "and then Valid_Condition (Context, Result) and then Valid_Flow (Context, Incoming) and then Incoming.Count = Result.Count" ++
  expectedTokens "and then Original_Start <= Text'Last + 1 and then Chain_Token (Text, Result.After) /= No_Chain," ++
  expectedTokens "Post => (Runtime => Valid_Condition (Context, Result) and then (Result.After = 0 or else Result.After in Result.After'Old .. Text'Last + 1)," ++
  expectedTokens "Static => Result =" ++ chainRhs ++
  expectedTokens "and then (if Valid_Read_Effect (Catalog, Policy.Watch, Result.Reads'Old) then Valid_Result_Reads (Catalog, Policy.Watch, Result.After, Result.Reads)))," ++
  expectedTokens "Subprogram_Variant => (Decreases => (Text'Last + 1) - Result.After, Decreases => 40)"

structure Checked (tokens : List String) : Prop where
  specification : ∀ s : Stage, procedureHeader s.procedure ";" tokens = some s.specification
  implementation : ∀ s : Stage, procedureHeader s.procedure "is" tokens = some header
  chainSpecification : procedureHeader "read_chain_into" ";" tokens = some chainSpec
  chainImplementation : procedureHeader "read_chain_into" "is" tokens = some chainHeader

structure Inputs where
  text : Source
  context : Predicate.Native.Context
  initials : ArrayBindings.InitializerCells.Storage
  catalog : Visibility.Catalog
  policy : NativeInput.Policy

def Inputs.frame (args : Inputs) : Frame :=
  ⟨args.text, args.context.model, args.initials, args.catalog, args.policy⟩

def Inputs.effects (args : Inputs) : ReadEffects.Context := ⟨args.context.model, args.catalog, args.policy.watch⟩

def Inputs.valid (args : Inputs) : Prop :=
  Compose.Expressions.ValidText args.text ∧ Predicate.Native.ValidContext args.text args.context ∧
    FunctionBindings.ValidMetadata args.text args.catalog.locals ∧ IntegerSubtypes.ValidEnvironment args.text args.catalog.subtypes ∧
    args.catalog.library.completed ≤ args.catalog.library.routines.length ∧
    (⟨args.policy.mask.first, args.policy.mask.after⟩ : Named.NameState).Valid args.text ∧
    (∀ slot, 0 < slot → slot ≤ ArrayBindings.maxElements → (args.initials slot).Bounded) ∧ args.catalog.library.Typed ∧
    Visibility.FormalNamesTyped args.catalog.formals ∧ WatchedObject.Typed args.policy.watch

def Inputs.validReads (args : Inputs) (reads : ReadEffect) : Prop :=
  PackageBindings.within reads.stateReads args.catalog.library.states.length = true ∧
    (args.policy.watch = none → reads.watchedObject = false) ∧
    (match args.catalog.role with
     | .noUserCalls | .closedLocal => reads.stateReads = PackageBindings.emptyStateSet
     | .main | .packageRoutine | .protectedAction =>
       let state := privateStateOf args.catalog.library args.policy.watch
       state ≠ 0 → reads.watchedObject = reads.stateReads.get state)

def Inputs.resultReads (args : Inputs) (result : Result) : Prop :=
  args.validReads result.reads ∧ (result.value.after = 0 → result.reads = noReads)

def Inputs.validCondition (args : Inputs) (result : Result) : Prop :=
  Predicate.Native.ValidFlow args.context result.value.whenTrue ∧ Predicate.Native.ValidFlow args.context result.value.whenFalse

/-- The out discriminant, fixed mask array and both discriminated Scalar_Flow
fields interpret their Ada types separately from the subprogram's Pre. -/
def ResultShape (count : Nat) (r : Result) : Prop :=
  r.count = count ∧ r.value.whenTrue.count = r.count ∧ r.value.whenFalse.count = r.count ∧ r.reads.Canonical

def Inputs.outputDomain (args : Inputs) (position : Nat) (facts : ActiveFlow) (count : Nat) : Prop :=
  args.valid ∧ position ≤ args.text.length + 1 ∧ Predicate.Native.ValidFlow args.context facts ∧ count = facts.count

def Inputs.chainDomain (args : Inputs) (old : Result) (incoming : ActiveFlow) (start : Nat) : Prop :=
  args.valid ∧ ResultShape old.count old ∧ 0 < old.value.after ∧ old.value.after ≤ args.text.length + 1 ∧
    args.validCondition old ∧ Predicate.Native.ValidFlow args.context incoming ∧ incoming.count = old.count ∧
    start ≤ args.text.length + 1 ∧ (chainOperator args.text old.value.after).isSome

structure Outputs where
  read : Stage → Inputs → Nat → ActiveFlow → Nat → Result
  chain : Inputs → Result → ActiveFlow → Nat → Result

structure Models where
  read : Stage → Relation
  tail : Tail

/-- GNATprove supplies the model-valued Static postcondition together with the
cursor/flow postcondition and read validity. The chain's read guarantee alone
is conditional on the incoming read set. -/
structure Refinement (models : Models) (outputs : Outputs) : Prop where
  read : ∀ s args position facts count, args.outputDomain position facts count →
    let result := outputs.read s args position facts count
    ResultShape count result ∧ args.validCondition result ∧
    (result.value.after = 0 ∨ position < result.value.after ∧ result.value.after ≤ args.text.length + 1) ∧
    result = models.read s args.frame position facts ∧ args.resultReads result
  chain : ∀ args old incoming start, args.chainDomain old incoming start →
    let result := outputs.chain args old incoming start
    ResultShape old.count result ∧ args.validCondition result ∧
    (result.value.after = 0 ∨ old.value.after ≤ result.value.after ∧ result.value.after ≤ args.text.length + 1) ∧
    result = models.tail args.frame old .shortAnd false incoming start ∧
    (args.validReads old.reads → args.resultReads result)

/-- Observe the concrete executable condition on every source cursor in its
actual precondition domain. The complete returned record includes rejection. -/
theorem condition_projection {models outputs} (verified : Refinement models outputs)
    (args : Inputs) (position : Nat) (facts : ActiveFlow) (count : Nat) (allowed : args.outputDomain position facts count)
    (g : ConditionGrammar args.text)
    (model : models.read .condition args.frame position facts =
      conditionBody.eval (models.read .relation) models.tail args.frame position facts)
    (head : models.read .relation args.frame position facts = project args.effects facts (g.read facts position))
    (visited : ∀ r, g.read facts position = some r →
      VisitedEquations args.frame args.effects g (models.read .relation) models.tail position facts facts.count r .shortAnd false) :
    outputs.read .condition args position facts count = project args.effects facts ((conditionChain g).read facts position) :=
  (verified.read .condition args position facts count allowed).2.2.2.1.trans <| model.trans <|
    ConditionNative.condition_projection (frame := args.frame) args.effects g (models.read .relation) models.tail position facts allowed.2.1 head visited

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Workers

