module

public import Silver.ProtectedApplicationGetterExecution
public import Silver.ProtectedApplicationBasicFlow

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Getter
open Compose Predicate PackageBindings ScalarFunctions ScalarFunctions.Occurrence
open ScalarFunctions.Occurrence.Mixed

/-- The semantic assignment keeps the exact source occurrence and actual
table produced by the protected getter. Its Boolean result refines neither
branch; the Integer result retains the declared return interval. -/
def assignmentRhs (file : OriginalFile) (catalog : Visibility.Catalog) (facts : ActiveFlow)
    (position : Nat) (kind : FunctionBindings.ScalarKind) (call : WrittenCall ReadExpression) : Assignments.Rhs :=
  match kind with
  | .integer => .integer ⟨callResult file position .integer call,
      (sourceSignature catalog call.header.callee).resultBounds⟩
  | .boolean => .boolean ⟨callResult file position .boolean call, facts, facts⟩

theorem assignmentRhs_expression (file catalog facts position kind call) :
    (assignmentRhs file catalog facts position kind call).expression = call.materialize file position kind := by
  cases kind <;> rfl

theorem assignmentRhs_domain {file catalog facts position kind call}
    (result : (sourceSignature catalog call.header.callee).resultKind = kind) :
    (assignmentRhs file catalog facts position kind call).domain =
      resultType (sourceSignature catalog call.header.callee) := by
  cases kind <;> simp only [assignmentRhs, Assignments.Rhs.domain, resultType, result]

theorem HeaderAt.result_bounded {text ctx catalog position kind header}
    (source : HeaderAt text ctx catalog position kind header) (typed : catalog.library.Typed)
    (completed : catalog.library.completed ≤ catalog.library.routines.length) :
    (sourceSignature catalog header.callee).resultBounds.Bounded := by
  obtain ⟨id, same, selected⟩ := source.selected
  have fields := Metadata.routineAt_typed typed selected.slot.1 (Nat.le_trans selected.slot.2.1 completed)
  rw [same]
  exact fields.2.2.2.2.2.2.2.2.2.2.1

/-- The existing statement checker accepts this exact whole-call RHS using
the protected head's result kind and the checks on its original arguments. -/
theorem assignmentRhs_checked {file ctx catalog facts position kind call bodies}
    (result : (sourceSignature catalog call.header.callee).resultKind = kind)
    (bounded : (sourceSignature catalog call.header.callee).resultBounds.Bounded)
    (nonempty : kind = .integer → (sourceSignature catalog call.header.callee).resultBounds.isEmpty = false)
    (checked : checkAt (expressionActualOps (callerAt ctx)) (call.materialize file position kind).nested bodies
      (ctx.flow facts) (call.entry file position kind ReadExpression.term).key =
        some (resultType (sourceSignature catalog call.header.callee))) :
    Statements.checkedRhs ctx bodies (ctx.flow facts) (assignmentRhs file catalog facts position kind call) = true := by
  cases kind with
  | integer =>
    have check : checkAt (expressionActualOps (callerAt ctx))
        (call.materialize file position .integer).nested bodies (ctx.flow facts)
        (call.entry file position .integer ReadExpression.term).key =
          some (.integer (sourceSignature catalog call.header.callee).resultBounds) := by
      simpa only [resultType, result] using checked
    change decide ((IntegerOperand.call (call.entry file position .integer ReadExpression.term).key).infer
      (checkAt (expressionActualOps (callerAt ctx)) (call.materialize file position .integer).nested bodies)
      (ctx.flow facts) = some (sourceSignature catalog call.header.callee).resultBounds) = true
    simp only [IntegerOperand.infer, show (call.entry file position .integer ReadExpression.term).key.kind = .integer from rfl,
      ne_eq, not_true_eq_false, ↓reduceIte, check, Option.bind_some, Integer.checked, nonempty rfl,
      Bool.false_eq_true, bounded, Integer.accepted, decide_true]
  | boolean =>
    have check : checkAt (expressionActualOps (callerAt ctx))
        (call.materialize file position .boolean).nested bodies (ctx.flow facts)
        (call.entry file position .boolean ReadExpression.term).key = some .boolean := by
      simpa only [resultType, result] using checked
    change ((BooleanOperand.call (call.entry file position .boolean ReadExpression.term).key).analyze
      (callerAt ctx) (checkAt (expressionActualOps (callerAt ctx))
        (call.materialize file position .boolean).nested bodies) (ctx.flow facts)).isSome = true
    simp only [BooleanOperand.analyze,
      show (call.entry file position .boolean ReadExpression.term).key.kind = .boolean from rfl,
      check, and_self, ↓reduceIte, Option.isSome_some]

theorem assignmentRhs_obligations {file ctx catalog facts position kind call bodies target}
    (checked : Statements.checkedRhs ctx bodies (ctx.flow facts)
      (assignmentRhs file catalog facts position kind call) = true)
    (write : target.check ctx.analysis (callerAt ctx).booleans
      (assignmentRhs file catalog facts position kind call).domain = true) :
    discharged ((assignmentRhs file catalog facts position kind call).obligations
      (callerAt ctx) bodies (ctx.flow facts) target) = true := by
  unfold Assignments.Rhs.obligations
  rw [discharged_append, target_obligations_discharge write, Bool.and_true]
  cases kind with
  | integer => exact integer_expression_obligations (of_decide_eq_true checked)
  | boolean =>
    obtain ⟨flows, analyzed⟩ := Option.isSome_iff_exists.mp checked
    exact boolean_expression_obligations analyzed

theorem assignmentRhs_evaluate {file ctx catalog facts position kind call bodies state value}
    (result : (sourceSignature catalog call.header.callee).resultKind = kind)
    (bounded : (sourceSignature catalog call.header.callee).resultBounds.Bounded)
    (evaluated : evaluateAt (expressionActualOps (callerAt ctx)) (call.materialize file position kind).nested
      bodies state (call.entry file position kind ReadExpression.term).key = some value)
    (contains : (resultType (sourceSignature catalog call.header.callee)).Contains value) :
    (assignmentRhs file catalog facts position kind call).evaluate ctx bodies state = some value := by
  rw [resultType, result] at contains
  cases kind with
  | integer =>
    cases value with
    | boolean flag | array value => exact False.elim contains
    | integer n =>
      have range := Integer.Interval.bounded_contains bounded contains
      change ((IntegerOperand.call (call.entry file position .integer ReadExpression.term).key).evaluate
        (evaluateAt (expressionActualOps (callerAt ctx)) (call.materialize file position .integer).nested bodies)
        state).map Value.integer = some (.integer n)
      simp only [IntegerOperand.evaluate,
        show (call.entry file position .integer ReadExpression.term).key.kind = .integer from rfl,
        ne_eq, not_true_eq_false, ↓reduceIte, evaluated, Option.bind_some, Integer.checkedValue, range, Option.map_some]
  | boolean =>
    cases value with
    | integer n | array value => exact False.elim contains
    | boolean flag =>
      change ((BooleanOperand.call (call.entry file position .boolean ReadExpression.term).key).evaluate
        (evaluateAt (expressionActualOps (callerAt ctx)) (call.materialize file position .boolean).nested bodies)
        state).map Value.boolean = some (.boolean flag)
      simp only [BooleanOperand.evaluate,
        show (call.entry file position .boolean ReadExpression.term).key.kind = .boolean from rfl,
        ne_eq, not_true_eq_false, ↓reduceIte, evaluated, Option.bind_some, Option.map_some]

end Silver.Packages.ProtectedObjects.Getter

namespace Silver.Packages.ProtectedObjects.ApplicationBasic
open Compose Predicate PackageBindings ApplicationPackages ScalarFunctions
open ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed

/-- The native getter guards establish the existing assignment check over
the complete declared destination domain. The physical semicolon cursor is
used only to recover the same successful scan and flow update. -/
theorem getter_target_checks (f : Frame) (value : ScalarExpression.Native.FullResult)
    (target : f.scalar ≠ 0 ∨ f.flag ≠ 0)
    (allowed : getter.rejected f value = false)
    (progress : f.input.scan.position < (assigned f value).scan.position)
    (base : ScalarMetadata.BaseReady f.ctx.scalarNames f.ctx.declarationCount)
    (booleans : f.ctx.booleanNames.length ≤ BooleanBindings.maxBindings)
    (count : f.input.scan.facts.count = f.ctx.scalarNames.length) (body : f.ctx.elaborating = false) :
    let target := functionAssignmentTarget f.text.bytes f.ctx f.input.scan
    let domain := ApplicationPackageBodies.Basic.callResultDomain ⟨value.after, f.kind, value.bounds⟩
    target.check f.ctx.analysis (callerAt f.ctx).booleans domain = true ∧
      target.after domain (f.ctx.flow f.input.scan.facts) = f.ctx.flow (assigned f value).scan.facts := by
  let call : CallResult := ⟨(assigned f value).scan.position, f.kind, value.bounds⟩
  have same : callAssignmentResult f.ctx f.input.scan f.scalar f.flag call = (assigned f value).scan := by
    have advanced : ¬ call.after ≤ f.input.scan.position := Nat.not_le.mpr progress
    rw [callAssignmentResult, ite_eq_right advanced]
    by_cases scalar : f.scalar ≠ 0
    · obtain ⟨mutable, nonempty, included⟩ := getter_scalar_guards scalar allowed
      rw [ite_eq_left scalar]
      have kind : call.kind = .integer := ite_eq_left scalar
      have guards : ¬ (call.kind ≠ .integer ∨
          !(ScalarExpression.binding f.ctx.scalarNames f.scalar).mutable ∨ call.bounds.isEmpty ∨
          !(call.bounds.included (ScalarExpression.binding f.ctx.scalarNames f.scalar).declaredBounds)) := by
        rw [kind]
        simp only [ne_eq, not_true_eq_false, mutable, Bool.not_true, Bool.false_eq_true,
          call, nonempty, included, or_self, not_false_eq_true]
      rw [ite_eq_right guards]
      simp only [call, assigned, ite_eq_left scalar]
    · have flag : f.flag ≠ 0 := target.resolve_left scalar
      rw [getter_rejected, ite_eq_right scalar] at allowed
      have mutable : (BooleanBindings.binding f.ctx.booleanNames f.flag).mutable = true := by
        simpa only [Bool.not_eq_false'] using allowed
      rw [ite_eq_right scalar]
      have kind : call.kind = .boolean := ite_eq_right scalar
      rw [ite_eq_left (And.intro flag (And.intro mutable kind))]
      simp only [call, assigned, ite_eq_right scalar]
  have positive : (callAssignmentResult f.ctx f.input.scan f.scalar f.flag call).position ≠ 0 := by
    rw [same]
    exact Nat.ne_of_gt (Nat.zero_lt_of_lt progress)
  have checked := ApplicationPackageBodies.Basic.assignment_result_checks
    (text := f.text.bytes) base booleans count body positive
  exact ⟨checked.2.1, checked.2.2.trans (congrArg (fun scan : BodyScan => f.ctx.flow scan.facts) same)⟩

end Silver.Packages.ProtectedObjects.ApplicationBasic
