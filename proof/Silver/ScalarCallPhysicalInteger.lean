module

public import Silver.ScalarCallPhysicalInputs
public import Silver.ScalarCallIntegerFullFlat
public import Silver.ScalarCallIntegerFullCallAt

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
open Predicate ScalarExpression ScalarExpression.Native OutputReader

variable {file : OriginalFile}

/-- The physical expression reader's source equations and native return
contracts at one active frame. The call contract also supplies the Ada
expression-result type for the declared return interval. -/
structure IntegerFrame (s : Site file) (a : FlatReader.Physical) (user : FlatReader.UserCall)
    (facts : ActiveFlow) : Prop where
  model : s.model facts = ArrayBindings.InitializerCells.flow s.context.model facts s.cells
  users : FlatReader.UserCursor user (s.integerFrame facts) file.prefixBytes
  userType : ∀ p mode, p ≤ file.prefixBytes.length + 1 →
    ResultType ((s.inMode mode).physicalCall user facts p .integer).toResult
  bodies : ∀ mode, FlatReader.BodyEquations a user (s.integerFrame facts) file.prefixBytes mode
  returns : ∀ mode, FlatReader.Returns a (s.integerFrame facts) file.prefixBytes mode
  workers : ∀ mode, TailContracts.Refines (a.readers mode) (a.groups mode) (s.integerFrame facts) file.prefixBytes

theorem IntegerFrame.inMode {s : Site file} {a user facts} (frame : IntegerFrame s a user facts) (m : ArrayReadMode) :
    IntegerFrame (s.inMode m) a user facts :=
  ⟨frame.model, frame.users, frame.userType, frame.bodies, frame.returns, frame.workers⟩

attribute [local irreducible] reachedSource selectedBodies

/-- At a selected call the physical atom reads the original argument list.
All other atoms use the physical scalar and array metadata and may recurse
only into a later index with array elements disabled. -/
theorem physical_atom_at (s : Site file) (tables : Tables s)
    (a : FlatReader.Physical) (out : Workers.Outputs) (user : FlatReader.UserCall)
    (facts : ActiveFlow) (native : IntegerFrame s a user facts) {p : Nat} (start : file.first ≤ p)
    (legal : s.inputs.outputDomain p facts facts.count)
    (body : s.CallBody a out user facts p .integer)
    (actuals : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 → s.IntegerAt a facts q ∧ s.ConditionAt out facts q)
    (index : ∀ q, p < q → q ≤ file.prefixBytes.length + 1 →
      FlatReader.read user (s.integerFrame facts) file.prefixBytes q true .noElements =
        integerResult s.inputs.effects s.bodies (s.model facts) ((s.readers.integer .noElements facts).read q)) :
    AtomSource.evaluate (AtomSource.modelCalls user (indexAt (FlatReader.read user)))
      (s.integerFrame facts) file.prefixBytes p s.policy.mode =
      integerResult s.inputs.effects s.bodies (s.model facts)
        ((IntegerNative.reachedAtom file s.context.model s.catalog s.policy.mask s.model s.bodies s.lengths s.policy.mode facts).read p) := by
  let f := s.integerFrame facts
  let read := NativeInput.implementation.eval (s.physicalInputs a out facts)
  by_cases chosen : integerCallGuard file s.context.model s.catalog s.policy.mask s.context.model.scalarNames p = true
  · have selected := selected_physical_call user (indexAt (FlatReader.read user)) file f p s.policy.mode (fun _ => rfl) chosen
    have typed : ResultType (UserCall.implementation.eval file s.context.model s.catalog s.policy.mask s.policy.watch p .integer read).toResult := by
      rw [← body]
      exact native.userType p s.policy.mode legal.2.1
    have call := IntegerNative.reached_call s.catalog s.policy s.model s.capture tables.locals tables.packages
      legal.1.2.2.2.2.1 s.lengths tables.ready facts legal.2.2.1.2.compatible legal.2.2.1.1 tables.arrays
      (tables.ranges facts legal.2.2.1) read (p := p)
      (fun formal q later b => s.input_at (actuals q later b).1 (actuals q later b).2 formal b)
      start legal.2.1 typed
    exact selected.trans (body.trans (call.trans (by simp only [IntegerNative.reachedAtom, primaries, ite_eq_left chosen]; rfl)))
  · have skipped := Bool.eq_false_iff.mpr chosen
    have plain := IntegerNative.noncall_projection file s.context.model s.catalog s.policy.mask s.policy.watch s.bodies
      facts s.cells user (FlatReader.read user) (s.readers.integer .noElements facts) p s.policy.mode legal.2.1 legal.1.1
      legal.1.2.2.2.2.2.1 legal.1.2.1.mask legal.1.2.1.2.2.1 legal.1.2.1.arrays legal.2.2.1.2.compatible
      legal.2.2.1.2.bounded legal.1.2.2.2.2.2.2.1 skipped (fun q later bound => (index q later bound).trans (by rw [native.model] <;> rfl))
    apply plain.trans
    simp only [IntegerNative.reachedAtom, primaries, ite_eq_right chosen]
    rw [native.model] <;> rfl

/-- The Integer half of one original-source induction step. The source
floor applies to all atoms of the precedence parser. Only strictly later
user-call payloads require the two physical readers. -/
theorem physical_expression_step (s : Site file) (tables : Tables s)
    (a : FlatReader.Physical) (out : Workers.Outputs) (user : FlatReader.UserCall)
    (facts : ActiveFlow) (native : IntegerFrame s a user facts) (sign : Bool) {p : Nat}
    (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (bodies : ∀ q m, p ≤ q → q ≤ file.prefixBytes.length + 1 → (s.inMode m).CallBody a out user facts q .integer)
    (children : ∀ q m, p < q → q ≤ file.prefixBytes.length + 1 →
      (s.inMode m).IntegerAt a facts q ∧ (s.inMode m).ConditionAt out facts q) :
    a.expressionAt (s.integerFrame facts) file.prefixBytes p sign s.policy.mode =
      integerResult s.inputs.effects s.bodies (s.model facts)
        ((integers (IntegerNative.reachedPrimary file s.context.model s.catalog s.policy.mask s.model
          s.bodies s.lengths s.policy.mode facts) sign).read p) := by
  have physical := FlatReader.physical_read a user legal.1.1 legal.1.2.1.arrays native.users
    native.bodies native.returns native.workers legal.2.1 sign s.policy.mode
  apply physical.trans
  apply IntegerNative.flat_expression tables.ready s.policy.watch facts legal.2.2.1.2.compatible legal.2.2.1.1
    user (s.integerFrame facts) native.users legal.1.2.1.arrays p start _ p sign s.policy.mode (Nat.le_refl _) legal.2.1
  intro q mode after bound index
  exact physical_atom_at (s.inMode mode) (tables.inMode mode) a out user facts (native.inMode mode) (Nat.le_trans start after)
    ⟨legal.1, bound, legal.2.2⟩ (bodies q mode after bound)
    (fun i later b => children i mode (Nat.lt_of_le_of_lt after later) b) index

/-- The scalar callbacks enable leading signs and use the saturated reached reader. -/
theorem physical_integer_step (s : Site file) (tables : Tables s)
    (a : FlatReader.Physical) (out : Workers.Outputs) (user : FlatReader.UserCall)
    (facts : ActiveFlow) (native : IntegerFrame s a user facts) {p : Nat}
    (start : file.first ≤ p) (legal : s.inputs.outputDomain p facts facts.count)
    (bodies : ∀ q m, p ≤ q → q ≤ file.prefixBytes.length + 1 → (s.inMode m).CallBody a out user facts q .integer)
    (children : ∀ q m, p < q → q ≤ file.prefixBytes.length + 1 →
      (s.inMode m).IntegerAt a facts q ∧ (s.inMode m).ConditionAt out facts q) :
    s.IntegerAt a facts p := by
  exact (physical_expression_step s tables a out user facts native true start legal bodies children).trans
    (IntegerNative.reached_result_unfold s.policy.watch s.policy.mode facts legal.2.1).symm

end Silver.ScalarFunctions.Occurrence.Mixed.ConditionNative.Reached
