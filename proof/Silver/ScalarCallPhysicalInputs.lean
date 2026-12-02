module

public import Silver.ScalarCallIntegerFullActuals
public import Silver.ScalarCallIntegerFullAtoms
public import Silver.ScalarInitializerFlatPhysical
public import Silver.ScalarCallConditionNativeStep

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Predicate ScalarExpression ScalarExpression.Native OutputReader

variable {file : OriginalFile}

def Site.inMode (s : Site file) (mode : ArrayReadMode) : Site file :=
  {s with policy := {s.policy with mode}}

theorem Tables.inMode {s : Site file} (tables : Tables s) (mode : ArrayReadMode) : Tables (s.inMode mode) :=
  ⟨tables.ready, tables.locals, tables.packages, tables.arrays, tables.zero, tables.ranges⟩

def Site.integerFrame (s : Site file) (facts : ActiveFlow) : FlatReader.Frame :=
  IntegerNative.atomFrame s.context.model s.catalog s.policy.mask s.policy.watch facts s.cells

def Site.physicalInteger (s : Site file) (a : FlatReader.Physical) (facts : ActiveFlow) (p : Nat) : FullResult :=
  a.expressionAt (s.integerFrame facts) file.prefixBytes p true s.policy.mode

noncomputable abbrev Site.IntegerAt (s : Site file) (a : FlatReader.Physical) (facts : ActiveFlow) (p : Nat) :=
  s.physicalInteger a facts p =
    integerResult s.inputs.effects s.bodies (s.model facts) ((s.readers.integer s.policy.mode facts).read p)

noncomputable abbrev Site.ConditionAt (s : Site file) (out : Workers.Outputs) (facts : ActiveFlow) (p : Nat) :=
  out.read .condition s.inputs p facts facts.count =
    project s.inputs.effects facts ((s.readers.condition s.policy.mode).read facts p)

/-- The two scalar branches of Read_Function_Input call the two executable
readers on the current frame. A nominal array uses the original name mask and
array lookup, independently of the scalar branches. -/
def Site.physicalInputs (s : Site file) (a : FlatReader.Physical) (out : Workers.Outputs)
    (facts : ActiveFlow) : NativeInput.Calls where
  masked := nominalMasked file s.context.model s.policy.mask
  array := arrayActualAfter file.prefixBytes s.context.model
  integer := s.physicalInteger a facts
  boolean := fun q => let r := out.read .condition s.inputs q facts facts.count; (r.value, r.reads)

def Site.physicalCall (s : Site file) (user : FlatReader.UserCall) (facts : ActiveFlow) (p : Nat)
    (kind : FunctionBindings.ScalarKind) : FullResult :=
  user file.prefixBytes s.context.model p facts s.catalog kind s.policy.mask s.policy.mode s.policy.watch s.cells

/-- The Read_User_Call body at its actual mode, watch, frame and source
cursor, with its argument helper evaluated on the physical scalar callbacks. -/
def Site.CallBody (s : Site file) (a : FlatReader.Physical) (out : Workers.Outputs)
    (user : FlatReader.UserCall) (facts : ActiveFlow) (p : Nat) (kind : FunctionBindings.ScalarKind) : Prop :=
  s.physicalCall user facts p kind = UserCall.implementation.eval file s.context.model s.catalog
    s.policy.mask s.policy.watch p kind (NativeInput.implementation.eval (s.physicalInputs a out facts))

def physicalLeaves (a : FlatReader.Physical) (user : FlatReader.UserCall) : BooleanLeafCalls where
  integer := fun text ctx p facts catalog policy cells => a.expressionAt
    (IntegerNative.atomFrame ctx catalog policy.mask policy.watch facts cells) text p true policy.mode
  user := fun frame p facts kind => user frame.text frame.context p facts frame.catalog kind
    frame.policy.mask frame.policy.mode frame.policy.watch frame.initials

noncomputable abbrev Site.actualGrammar (s : Site file) (facts : ActiveFlow) :=
  (s.readers.atFlow s.context.model s.policy.mask s.model s.bodies facts).input s.policy.mode

attribute [local irreducible] reachedSource selectedBodies

theorem Site.input_at (s : Site file) {a out facts p}
    (integer : s.IntegerAt a facts p) (boolean : s.ConditionAt out facts p)
    (formal : FunctionBindings.Formal) (bound : p ≤ file.prefixBytes.length + 1) :
    NativeInput.implementation.eval (s.physicalInputs a out facts) formal p =
      NativeInput.projected s.inputs.effects ((s.actualGrammar facts).read formal p) := by
  let reference := NativeInput.callsAt file s.context.model s.catalog s.policy facts s.model s.bodies s.lengths
  have projected : NativeInput.implementation.eval reference formal p =
      NativeInput.projected s.inputs.effects ((s.actualGrammar facts).read formal p) :=
    @NativeInput.reached_projection file s.context.model s.catalog s.policy facts s.model s.bodies s.lengths formal p bound
  apply Eq.trans _ projected
  apply IntegerNative.input_scalars_at reference _ _ formal p integer
  change ((out.read .condition s.inputs p facts facts.count).value, (out.read .condition s.inputs p facts facts.count).reads) = _
  rw [boolean]
  change _ = match (s.readers.condition s.policy.mode).read facts p with
    | none => (invalidCondition facts, ScalarReadEffects.noReads)
    | some r => (r.result, effects s.inputs.effects r)
  cases h : (s.readers.condition s.policy.mode).read facts p <;> rfl

/-- The Boolean leaf reads its component index at a strictly later cursor in
No_Elements mode. Its called routine observes scalar arguments only at the
strictly later association payloads, in the caller's original mode. -/
theorem physical_leaf_at (s : Site file) (tables : Tables s)
    (a : FlatReader.Physical) (out : Workers.Outputs) (user : FlatReader.UserCall)
    {facts p} (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (body : s.CallBody a out user facts p .boolean)
    (indices : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 → (s.inMode .noElements).IntegerAt a facts q)
    (actuals : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 → s.IntegerAt a facts q ∧ s.ConditionAt out facts q) :
    booleanLeaf.eval (physicalLeaves a user) s.inputs.frame p facts =
      leafProjection s.inputs.effects (s.flags.read facts p) := by
  let g := s.actualGrammar facts
  let read := NativeInput.implementation.eval (s.physicalInputs a out facts)
  let ref := fun f q => NativeInput.projected s.inputs.effects (g.read f q)
  have source : s.readers.Valid s.context.model s.model s.bodies := by
    unfold Site.readers reachedSource
    exact reachedDepth_valid tables.ready _
  apply boolean_leaf_projection s.context.model s.cells s.catalog s.policy facts s.model s.capture
    tables.locals tables.packages legal.1.2.2.2.2.1 s.readers source tables.ready.original start legal.2.1
    legal.1.1 legal.1.2.2.2.2.2.1 legal.1.2.1.mask tables.arrays legal.2.2.1.2.compatible
    legal.2.2.1.1 (tables.ranges facts legal.2.2.1) (physicalLeaves a user) ref indices
  · apply body.trans
    apply UserCall.input_suffix s.context.model s.catalog s.policy.mask s.policy.watch g .boolean
      (read := read) (reference := ref) (fun _ _ _ => rfl) _ legal.2.1
    intro formal q later bound
    obtain ⟨integer, boolean⟩ := actuals q later bound
    exact s.input_at integer boolean formal bound
  · exact fun _ _ _ => rfl

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
