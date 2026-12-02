module

public import Silver.ScalarCallPhysicalReading
public import Silver.ScalarInitializerFlatWitness

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Predicate ScalarExpression ScalarExpression.Native OutputReader NativeText

/-- The executable and ghost routines are selected once for the compiler.
A String scanner is selected by its actual native arguments. -/
structure PhysicalWorkers where
  integer : FlatReader.Physical
  user : FlatReader.UserCall
  helpers : Predicate.Native.ScalarHelpers.Calls
  models : Workers.Models
  out : Workers.Outputs
  strings : Workers.Inputs → ActiveFlow → WorkerSource.Calls

def callFrame (args : Workers.Inputs) (f : ActiveFlow) : FlatReader.Frame :=
  IntegerNative.atomFrame args.context.model args.catalog args.policy.mask args.policy.watch f args.initials

def PhysicalWorkers.integerAt (w : PhysicalWorkers) (args : Workers.Inputs) (f : ActiveFlow) (p : Nat) : FullResult :=
  w.integer.expressionAt (callFrame args f) args.text p true args.policy.mode

def PhysicalWorkers.userAt (w : PhysicalWorkers) (args : Workers.Inputs) (f : ActiveFlow) (p : Nat)
    (kind : FunctionBindings.ScalarKind) : FullResult :=
  w.user args.text args.context.model p f args.catalog kind args.policy.mask args.policy.mode args.policy.watch args.initials

def PhysicalWorkers.inputCalls (w : PhysicalWorkers) (file : OriginalFile) (args : Workers.Inputs)
    (f : ActiveFlow) : NativeInput.Calls where
  masked := nominalMasked file args.context.model args.policy.mask
  array := arrayActualAfter args.text args.context.model
  integer := w.integerAt args f
  boolean := fun p => let r := w.out.read .condition args p f f.count; (r.value, r.reads)

def PhysicalWorkers.relationCalls (w : PhysicalWorkers) (file : OriginalFile) (args : Workers.Inputs) : RelationCalls where
  classify := fun _ q => Classifier.eval Classifier.branches file args.context.model args.catalog args.policy.mask q
  integer := fun _ q f => w.integerAt args f q
  scalarCondition := fun _ p q f l r op =>
    fromScalarCondition (Predicate.Native.ScalarHelpers.fullScalarCondition w.helpers args.text args.context p q f l r op)
  character := fun _ q f => characterBody.fromReader args.text
    (CharacterAtom.read args.text args.context.model (w.integerAt args f)) q f
  string := fun _ q f => (w.strings args f).expression q

/-- Interpretations of the literal bodies on their physical arguments. The
selected source file supplies the unit boundary for the argument association
reader. None of these equations refers to a semantic program or a reached
grammar. -/
structure PhysicalWorkers.BodyEquations (w : PhysicalWorkers) : Prop where
  integer : ∀ (args : Workers.Inputs) (f : ActiveFlow), args.valid → Predicate.Native.ValidFlow args.context f → ∀ mode,
    FlatReader.BodyEquations w.integer w.user (callFrame args f) args.text mode
  user : ∀ (file : OriginalFile) (args : Workers.Inputs) p (f : ActiveFlow) kind, args.text = file.prefixBytes → file.first ≤ p → args.outputDomain p f f.count →
    w.userAt args f p kind = UserCall.implementation.eval file args.context.model args.catalog args.policy.mask
      args.policy.watch p kind (NativeInput.implementation.eval (w.inputCalls file args f))
  chain : ∀ args, Workers.Definitions args w.models
  boolean : ∀ (args : Workers.Inputs) p (f : ActiveFlow), args.outputDomain p f f.count → w.models.read .booleanRelation args.frame p f =
    booleanRelationBody.eval (w.models.read .booleanFactor) args.frame p f
  factor : ∀ (args : Workers.Inputs) p (f : ActiveFlow), args.outputDomain p f f.count → w.models.read .booleanFactor args.frame p f =
    factorBody.eval (w.models.read .primary) args.frame p f
  primary : ∀ (args : Workers.Inputs) p (f : ActiveFlow), args.outputDomain p f f.count → w.models.read .primary args.frame p f =
    primaryBody.eval (booleanLeaf.eval (physicalLeaves w.integer w.user)) (w.models.read .condition) args.frame p f
  relation : ∀ (file : OriginalFile) (args : Workers.Inputs) p (f : ActiveFlow), args.text = file.prefixBytes → args.outputDomain p f f.count →
    w.models.read .relation args.frame p f =
      relationBody.eval (w.relationCalls file args) (w.models.read .booleanRelation) args.frame p f
  text : ∀ (args : Workers.Inputs) (f : ActiveFlow), args.valid → Predicate.Native.ValidFlow args.context f →
    WorkerSource.Equations (w.strings args f) args.text args.context.model.elaborating
      (fun p => ValueAtom.read args.text args.context.model p (w.integerAt args f))
  scalar : Predicate.Native.ScalarHelpers.DefinitionEquations w.helpers

/-- The procedure postconditions, scalar helper interpretation and Ada
result-type bounds are independent of the input program's semantic reading. -/
structure PhysicalWorkers.ReturnContracts (w : PhysicalWorkers) : Prop where
  cursor : ∀ (args : Workers.Inputs) (f : ActiveFlow), args.valid → Predicate.Native.ValidFlow args.context f →
    FlatReader.UserCursor w.user (callFrame args f) args.text
  userType : ∀ (args : Workers.Inputs) (f : ActiveFlow), args.valid → Predicate.Native.ValidFlow args.context f → ∀ p, p ≤ args.text.length + 1 →
    ResultType (w.userAt args f p .integer).toResult
  integer : ∀ (args : Workers.Inputs) (f : ActiveFlow), args.valid → Predicate.Native.ValidFlow args.context f → ∀ mode,
    FlatReader.Returns w.integer (callFrame args f) args.text mode
  loops : ∀ (args : Workers.Inputs) (f : ActiveFlow), args.valid → Predicate.Native.ValidFlow args.context f → ∀ mode,
    TailContracts.Refines (w.integer.readers mode) (w.integer.groups mode) (callFrame args f) args.text
  condition : Workers.Refinement w.models w.out
  text : ∀ (args : Workers.Inputs) (f : ActiveFlow), args.valid → Predicate.Native.ValidFlow args.context f → WorkerSource.Returns (w.strings args f) args.text
  scalar : Predicate.Native.ScalarHelpers.PrimitiveMeaning w.helpers

structure PhysicalLibrary extends PhysicalWorkers where
  equations : toPhysicalWorkers.BodyEquations
  contracts : toPhysicalWorkers.ReturnContracts
  /-- The omitted execution context of a default call is independent of its
  explicit name, mask and array arguments. Retain source and return evidence
  on every representable native frame of these same physical workers. -/
  rawInteger : ∀ c f text, TailContracts.FrameDomain text c f →
    (∀ mode, FlatReader.BodyEquations integer user f text mode) ∧
    (∀ mode, FlatReader.Returns integer f text mode) ∧
    (∀ mode, TailContracts.Refines (integer.readers mode) (integer.groups mode) f text)

variable {file : OriginalFile}

/-- The reached tables and the model of the actual native array cells belong
to the compilation invocation. Its earlier definitions, capture and package
rows can differ between two calls to the same workers. -/
structure InvocationFacts (s : Site file) : Prop extends Tables s where
  storage : ∀ f, s.inputs.valid → Predicate.Native.ValidFlow s.context f →
    s.model f = ArrayBindings.InitializerCells.flow s.context.model f s.cells

namespace PhysicalLibrary

/-- A scalar or array declaration that passes values and omits the execution
context uses the same Integer worker as its executable callers. Both sign
choices, masks, all array modes and the rejecting cursor are covered. -/
theorem default_table (w : PhysicalLibrary) {text : Source} {names : ScalarExpression.Environment} {first after p : Nat}
    (valid : ValidText text) (named : ValidEnvironment text names) (mask : ValidMask text first after)
    {arrays : ArrayBindings.Table} (metadata : ArrayBindings.ValidTable text arrays)
    {values : ArrayBindings.Initials} (initials : ArrayBindings.ValidInitials values) (elaborating sign : Bool)
    (mode : ArrayReadMode) (within : p ≤ text.length + 1) :
    w.integer.expressionAt (FlatReader.defaultFrame names first after arrays
      (ArrayBindings.InitializerCells.ofList (values.map Integer.Interval.singleton)) elaborating) text p sign mode =
      Initializers.PackageNoCalls.unobserved (ArrayGrammar.read text p names arrays first after sign values elaborating mode) := by
  obtain ⟨bodies, returns, loops⟩ := w.rawInteger _ _ _
    (FlatReader.default_frame_contracts valid named mask metadata initials elaborating)
  exact FlatReader.physical_default_table w.integer w.user valid named mask metadata initials elaborating sign mode within
    bodies returns loops

attribute [local irreducible] reachedSource selectedBodies

variable (w : PhysicalLibrary) (s : Site file)

private theorem declarations (h : InvocationFacts s) : ReaderDeclarations s w.integer w.user w.models w.out where
  integer f valid flow := {
    model := h.storage f valid flow
    users := w.contracts.cursor s.inputs f valid flow
    userType := fun p mode bounded => w.contracts.userType (s.inMode mode).inputs f valid flow p bounded
    bodies := w.equations.integer s.inputs f valid flow
    returns := w.contracts.integer s.inputs f valid flow
    workers := w.contracts.loops s.inputs f valid flow }
  call mode p f kind started domain := w.equations.user file (s.inMode mode).inputs p f kind rfl started domain
  condition mode := {
    toDefinitions := w.equations.chain (s.inMode mode).inputs
    boolean := fun p f _ => w.equations.boolean (s.inMode mode).inputs p f
    factor := fun p f _ => w.equations.factor (s.inMode mode).inputs p f
    primary := fun p f _ => w.equations.primary (s.inMode mode).inputs p f }

private theorem relations (mode : ArrayReadMode) :
    RelationBodies (s.inMode mode) w.integer w.helpers w.models (w.strings (s.inMode mode).inputs) where
  relation p f := w.equations.relation file (s.inMode mode).inputs p f rfl
  text f := w.equations.text (s.inMode mode).inputs f
  returns f := w.contracts.text (s.inMode mode).inputs f

variable (h : InvocationFacts s)
include h

theorem readers (p : Nat) (f : ActiveFlow) (count : Nat) (started : file.first ≤ p)
    (legal : s.inputs.outputDomain p f count) :
    s.IntegerAt w.integer f p ∧
      w.out.read .condition s.inputs p f count = project s.inputs.effects f ((s.readers.condition s.policy.mode).read f p) :=
  physical_readers s h.toTables w.integer w.user w.helpers w.models w.out _ (w.declarations s h) w.contracts.condition
    w.contracts.scalar w.equations.scalar (w.relations s) p f count started legal

theorem expression (p : Nat) (f : ActiveFlow) (sign : Bool) (started : file.first ≤ p)
    (legal : s.inputs.outputDomain p f f.count) :
    w.integer.expressionAt (callFrame s.inputs f) file.prefixBytes p sign s.policy.mode =
      integerResult s.inputs.effects s.bodies (s.model f)
        ((integers (IntegerNative.reachedPrimary file s.context.model s.catalog s.policy.mask s.model
          s.bodies s.lengths s.policy.mode f) sign).read p) :=
  physical_expression s h.toTables w.integer w.user w.helpers w.models w.out _ (w.declarations s h) w.contracts.condition
    w.contracts.scalar w.equations.scalar (w.relations s) p f sign started legal

theorem input (formal : FunctionBindings.Formal) (p : Nat) (f : ActiveFlow) (started : file.first ≤ p)
    (legal : s.inputs.outputDomain p f f.count) :
    NativeInput.implementation.eval (w.inputCalls file s.inputs f) formal p =
      NativeInput.projected s.inputs.effects ((s.actualGrammar f).read formal p) :=
  physical_input s h.toTables w.integer w.user w.helpers w.models w.out _ (w.declarations s h) w.contracts.condition
    w.contracts.scalar w.equations.scalar (w.relations s) formal p f started legal

/-- Both executable scalar callees return the complete records used by the
original declaration and statement readers, including every occurrence read. -/
theorem callsAt (p : Nat) (f : ActiveFlow) (count : Nat) (started : file.first ≤ p)
    (legal : s.inputs.outputDomain p f count) :
    let source := NativeInput.callsAt file s.context.model s.catalog s.policy f s.model s.bodies s.lengths
    w.integerAt s.inputs f p = source.integer p ∧
      ((w.out.read .condition s.inputs p f count).value, (w.out.read .condition s.inputs p f count).reads) =
        source.boolean p := by
  obtain ⟨integer, boolean⟩ := w.readers s h p f count started legal
  refine ⟨integer, ?_⟩
  rw [boolean]
  change _ = match (s.readers.condition s.policy.mode).read f p with
    | none => (invalidCondition f, ScalarReadEffects.noReads)
    | some r => (r.result, effects s.inputs.effects r)
  cases (s.readers.condition s.policy.mode).read f p <;> rfl

theorem input_callsAt (formal : FunctionBindings.Formal) (p : Nat) (f : ActiveFlow) (started : file.first ≤ p)
    (legal : s.inputs.outputDomain p f f.count) :
    NativeInput.implementation.eval (w.inputCalls file s.inputs f) formal p =
      NativeInput.implementation.eval (NativeInput.callsAt file s.context.model s.catalog s.policy f s.model
        s.bodies s.lengths) formal p :=
  (w.input s h formal p f started legal).trans
    (@NativeInput.reached_projection file s.context.model s.catalog s.policy f s.model
      s.bodies s.lengths formal p legal.2.1).symm

end PhysicalLibrary
end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
