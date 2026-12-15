module

public import Silver.ScalarCallPhysicalTypes
public import Silver.ScalarCallPhysicalFlowWrapper
public import Silver.ScalarCallConditionNativeModelContracts
public import Silver.ScalarCallInputTailSource
public import Silver.ScalarCallRoutineCatalogNative
public import Silver.ScalarCallFunctionFormalsNative
public import Silver.ScalarOutputLiteralSource
public import Silver.ScalarOutputReaderPolicy
public import Silver.ScalarFlowBindingSource
public import Silver.PredicateFunctionCallNative
public import Silver.ScalarCallPhysicalPrimitiveImports

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
open Predicate ScalarExpression ScalarExpression.Native OutputReader FlatReader TailContracts NativeText
open Silver.SourceBridge

structure ArgumentSources (tokens : List String) : Prop where
  catalog : RoutineCatalogNative.Checked tokens
  head : FunctionHeadNative.Checked tokens
  getterHead : Packages.ProtectedObjects.Resolution.GetterHead.Checked tokens
  formals : FunctionHeadNative.FormalsChecked tokens
  input : NativeInput.Checked tokens
  step : NativeArguments.StepChecked tokens
  loop : NativeArguments.LoopChecked tokens
  included : Silver.Source.expressionBody "included" tokens = some Predicate.FunctionCallNative.includedBody.render
  array : Silver.Source.expressionBody "array_actual_after" tokens = some Predicate.FunctionCallNative.arrayActualBody.render
  effects : OutputReadEffects.Checked tokens

structure RelationSources (tokens : List String) : Prop where
  classifier : Classifier.Checked tokens
  groups : GroupScan.Native.Checked tokens
  head : FunctionHeadNative.Checked tokens
  character : CharacterChecked tokens
  text : NativeText.Contracts.Checked tokens
  literal : LiteralSource.Checked tokens
  scalars : Predicate.Native.ScalarHelpers.Checked tokens
  primitiveAdapters : ScalarPrimitives.Checked tokens
  wrappers : FlowWrappers.Checked tokens

structure IntegerContracts (tokens : List String) : Prop where
  forward : OutputReader.Contracts.Checked tokens
  policy : OutputReader.Contracts.Policy.Checked tokens

structure Sources (tokens : List String) : Prop where
  arithmetic : OutputReader.Checked tokens
  grouping : GroupSource.Checked tokens
  signed : SignedSource.Checked tokens
  atom : AtomSource.Checked tokens
  index : ArrayAtom.Checked tokens
  binding : FlowReader.BindingSource.Checked tokens
  integerContracts : IntegerContracts tokens
  integerLoops : TailContracts.Checked tokens
  arguments : ArgumentSources tokens
  user : UserCall.Checked tokens
  callContracts : NativeArguments.ContractsChecked tokens
  leaf : BooleanLeafChecked tokens
  relations : RelationSources tokens
  models : RelationModelsChecked tokens
  tail : TailChecked tokens
  modelContracts : ModelContracts.Checked tokens
  conditions : Workers.Checked tokens
  strings : WorkerSource.ContractChecked tokens

/-- Interpret each selected model's syntax with the callees actually named
by that model. Recursive calls pass the original worker arguments unchanged
except for the explicit record updates performed by the source tree. -/
structure ConditionExecution (tokens : List String) (w : PhysicalWorkers) : Prop where
  condition : Selected (Silver.Source.expressionBody "condition_model" tokens) ConditionBody.render conditionBody (fun tree =>
    ∀ (a : Workers.Inputs) p (f : ActiveFlow), a.outputDomain p f f.count → w.models.read .condition a.frame p f =
      tree.eval (w.models.read .relation) w.models.tail a.frame p f)
  tail : Selected (Silver.Source.expressionBody "condition_tail" tokens) TailBody.render tailBody (fun tree =>
    ∀ (a : Workers.Inputs) old op seen incoming start, a.tailDomain old incoming start →
      w.models.tail a.frame old op seen incoming start =
        tree.eval (w.models.read .relation) w.models.tail a.frame old op seen incoming start)
  boolean : Selected (Silver.Source.expressionBody "boolean_relation_model" tokens) BooleanRelationBody.render booleanRelationBody (fun tree =>
    ∀ (a : Workers.Inputs) p (f : ActiveFlow), a.outputDomain p f f.count →
      w.models.read .booleanRelation a.frame p f = tree.eval (w.models.read .booleanFactor) a.frame p f)
  factor : Selected (Silver.Source.expressionBody "boolean_factor_model" tokens) FactorBody.render factorBody (fun tree =>
    ∀ (a : Workers.Inputs) p (f : ActiveFlow), a.outputDomain p f f.count →
      w.models.read .booleanFactor a.frame p f = tree.eval (w.models.read .primary) a.frame p f)
  primary : BooleanLeafChecked tokens → OutputReadEffects.Checked tokens → Selected (Silver.Source.expressionBody "primary_model" tokens)
    PrimaryBody.render primaryBody (fun tree => ∀ (a : Workers.Inputs) p (f : ActiveFlow), a.outputDomain p f f.count →
      w.models.read .primary a.frame p f =
        tree.eval (booleanLeaf.eval (physicalLeaves w.integer w.user)) (w.models.read .condition) a.frame p f)
  relation : RelationSources tokens →
    functionHeader "read_integer_expression" "is" tokens = some (OutputReader.Helper.header .expression) →
    Selected (Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_scalar_in_flow" tokens)
      ScalarForward.Call.body ScalarForward.call (fun wrapper =>
        Selected (Silver.Source.expressionBody "relation_model" tokens) RelationBody.render relationBody
          (fun tree => ∀ (file : OriginalFile) (a : Workers.Inputs) p (f : ActiveFlow), a.text = file.prefixBytes →
            a.outputDomain p f f.count → w.models.read .relation a.frame p f =
              tree.eval (wrapper.relationCalls w file a) (w.models.read .booleanRelation) a.frame p f))

/-- The string step/tail source has its own complete checked tree and its
executable entry has a functional native postcondition. They share the
same Integer callback as the selected condition and user-call bodies. -/
structure StringExecution (tokens : List String) (w : PhysicalWorkers) : Prop where
  step : NativeText.Contracts.Checked tokens → LiteralSource.Checked tokens →
    Silver.Source.expressionBody "expression_step" tokens = some WorkerSource.stepBody →
    ∀ (a : Workers.Inputs) (f : ActiveFlow), a.valid → Predicate.Native.ValidFlow a.context f →
      ∀ state, WorkerSource.StateDomain a.text state →
        (w.strings a f).step state = WorkerSource.stepTree.eval ⟨a.text, a.context.model.elaborating, state,
          WorkerSource.operand a.text (fun p => ValueAtom.read a.text a.context.model p (w.integerAt a f)) state⟩
  tail : Silver.Source.expressionBody "expression_tail" tokens = some WorkerSource.tailBody →
    ∀ (a : Workers.Inputs) (f : ActiveFlow), a.valid → Predicate.Native.ValidFlow a.context f →
      ∀ state, WorkerSource.StateDomain a.text state → (w.strings a f).tail state =
        if state.position = 0 then NativeText.invalid else if state.complete then state.result else
          let next := (w.strings a f).step state
          if next.position = 0 then NativeText.invalid else if next.complete then next.result else (w.strings a f).tail next

structure Execution (tokens : List String) (w : PhysicalWorkers) : Prop where
  integer : ArrayAtom.Checked tokens → FlowReader.BindingSource.Checked tokens → OutputReadEffects.Checked tokens →
    ∀ c f text mode, FrameDomain text c f → IntegerBodies tokens w f text mode
  /-- Read_Many_Inputs uses its checked Static equality to Input_Tail_Model
  for the same counted loop and actual argument frame. -/
  user : ArgumentSources tokens → NativeArguments.ContractsChecked tokens → Selected (Compose.BooleanDeclarationNative.SourceChecks.ordinaryFunction "read_user_call" tokens)
    UserCall.Body.render UserCall.implementation (fun tree => ∀ (file : OriginalFile) (a : Workers.Inputs) p (f : ActiveFlow) kind,
      a.text = file.prefixBytes → file.first ≤ p → a.outputDomain p f f.count →
        w.userAt a f p kind = tree.eval file a.context.model a.catalog a.policy.mask a.policy.watch p kind
          (NativeInput.implementation.eval (w.inputCalls file a f)))
  condition : ConditionExecution tokens w
  text : StringExecution tokens w
  scalar : Predicate.Native.ScalarHelpers.Checked tokens → Predicate.Native.ScalarHelpers.DefinitionEquations w.helpers
  /-- The selected scalar helpers call the interpreted lexical, interval and
  scalar-expression libraries on the same worker slots for every caller. -/
  primitiveImports : ScalarPrimitives.Checked tokens → ScalarPrimitives.Imports w.helpers

/-- Native postcondition interpretations are separate from execution of the
selected expressions. Each one concerns the native result and its direct
ghost callee, independently of any source-program grammar. -/
structure NativeContracts (tokens : List String) (w : PhysicalWorkers) : Prop where
  integer : IntegerContracts tokens → OutputReader.Contracts.VerifiedOn w.integer
  loops : TailContracts.Checked tokens → TailContracts.Verified w.integer.readers w.integer.groups
  user : NativeArguments.ContractsChecked tokens → OutputReader.Contracts.Policy.Checked tokens →
    ∀ (a : Workers.Inputs) p (f : ActiveFlow) kind,
    a.outputDomain p f f.count → let v := w.userAt a f p kind
    v.Typed ∧ (v.after = 0 ∨ p < v.after ∧ v.after ≤ a.text.length + 1)
  condition : Workers.Checked tokens → ModelContracts.Checked tokens → OutputReader.Contracts.Policy.Checked tokens →
    Workers.Refinement w.models w.out
  textStep : functionHeader "expression_step" ";" tokens = some WorkerSource.stepSpecification →
    ∀ (a : Workers.Inputs) (f : ActiveFlow), a.valid → Predicate.Native.ValidFlow a.context f → ∀ state,
      WorkerSource.StateDomain a.text state → let next := (w.strings a f).step state
      WorkerSource.StateDomain a.text next ∧ (next.position = 0 ∨ next.complete = true ∨ state.position < next.position)
  textEntry : functionHeader "expression_at" ";" tokens = some WorkerSource.expressionSpecification →
    ∀ (a : Workers.Inputs) (f : ActiveFlow), a.valid → Predicate.Native.ValidFlow a.context f → ∀ p,
      p ≤ a.text.length + 1 → (w.strings a f).expression p = (w.strings a f).tail (WorkerSource.seed p)

variable {tokens : List String} {w : PhysicalWorkers}

theorem Execution.integer_bodies (exec : Execution tokens w) (s : Sources tokens) {c f text mode}
    (valid : FrameDomain text c f) : FlatReader.BodyEquations w.integer w.user f text mode :=
  (exec.integer s.index s.binding s.arguments.effects c f text mode valid).equations s.arithmetic s.grouping s.atom s.signed

theorem bodyEquations (s : Sources tokens) (exec : Execution tokens w) (native : NativeContracts tokens w) :
    w.BodyEquations where
  integer a f valid flow mode := exec.integer_bodies s (mode := mode) (frame_domain (args := a) (f := f) valid flow)
  user := exec.user s.arguments s.callContracts s.user.body
  chain a := ⟨exec.condition.tail s.tail.tail a, exec.condition.condition s.tail.condition a⟩
  boolean := exec.condition.boolean s.models.booleanRelation
  factor := exec.condition.factor s.models.factor
  primary := exec.condition.primary s.leaf s.arguments.effects s.models.primary
  relation file a p f bytes domain := by
    have result := exec.condition.relation s.relations (s.arithmetic.header .expression)
      (ScalarForward.checked_body s.relations.wrappers) s.models.relation file a p f bytes domain
    simpa only [ScalarForward.call_relations] using result
  text a f valid flow := ⟨exec.text.step s.relations.text s.relations.literal s.strings.workers.step a f valid flow,
    exec.text.tail s.strings.workers.tail a f valid flow, native.textEntry s.strings.expressionDeclaration a f valid flow⟩
  scalar := exec.scalar s.relations.scalars

theorem returnContracts (s : Sources tokens) (exec : Execution tokens w) (native : NativeContracts tokens w) : w.ReturnContracts where
  cursor a f valid flow _ p bound mode := by
    let m := {a with policy := {a.policy with mode}}
    obtain absent | ok := (native.user s.callContracts s.integerContracts.policy m p f .integer ⟨valid, bound, flow, rfl⟩).2
    · exact Or.inl absent
    · exact Or.inr ⟨Nat.le_of_lt ok.1, ok.2⟩
  userType a f valid flow p bound := (native.user s.callContracts s.integerContracts.policy a p f .integer
    ⟨valid, bound, flow, rfl⟩).1.1
  integer a f valid flow mode := (native.integer s.integerContracts a.context _ _ mode (frame_domain valid flow)).returns
    (native.loops s.integerLoops a.context _ _ mode (frame_domain valid flow))
  loops a f valid flow mode := native.loops s.integerLoops a.context _ _ mode (frame_domain valid flow)
  condition := native.condition s.conditions s.modelContracts s.integerContracts.policy
  text a f valid flow := {
    step := fun state legal => (native.textStep s.strings.stepDeclaration a f valid flow state legal).1
    progress := fun state legal => (native.textStep s.strings.stepDeclaration a f valid flow state legal).2 }
  scalar := (exec.primitiveImports s.relations.primitiveAdapters).meaning

def library (s : Sources tokens) (exec : Execution tokens w) (native : NativeContracts tokens w) : PhysicalLibrary :=
  {toPhysicalWorkers := w, equations := bodyEquations s exec native, contracts := returnContracts s exec native
   rawInteger := fun c f text domain =>
     ⟨fun mode => exec.integer_bodies s (mode := mode) domain,
      fun mode => (native.integer s.integerContracts c f text mode domain).returns
        (native.loops s.integerLoops c f text mode domain),
      fun mode => native.loops s.integerLoops c f text mode domain⟩}

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached.PhysicalSource
