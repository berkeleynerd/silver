module

public import Silver.ProtectedEnvironmentReached
public import Silver.ProtectedOrdinaryOutputSequence
public import Silver.ScalarControlPackageOutputAssignments

@[expose] public section

namespace Silver.Packages.ProtectedObjects.EnvironmentTrace
open Compose Predicate PackageBindings ApplicationPackageBodies
open ScalarFunctions ScalarFunctions.Occurrence ScalarFunctions.Occurrence.Mixed
open ScalarFunctions.ExpressionFunctions OrdinaryOutputs

/-- Invert the successful whole-call operand, retaining the actual result
before the destination write. Checking the Integer range cannot change it. -/
theorem output_value {file position kind} {call : WrittenCall ReadExpression} {evaluate state value}
    (ran : (call.materialize file position kind).term.evaluate evaluate state = some value) :
    evaluate state (call.entry file position kind ReadExpression.term).key = some value := by
  cases kind with
  | integer =>
    let key := (call.entry file position .integer ReadExpression.term).key
    change ((IntegerOperand.call key).evaluate evaluate state).map Value.integer = some value at ran
    obtain ⟨n, evaluated, rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [IntegerOperand.evaluate, ite_eq_right (fun h => h (show key.kind = .integer from rfl))] at evaluated
    obtain ⟨v, root, checked⟩ := Option.bind_eq_some_iff.mp evaluated
    cases v with
    | integer m =>
      change Integer.checkedValue m = some n at checked
      unfold Integer.checkedValue at checked
      split at checked
      · cases checked
        exact root
      · contradiction
    | boolean | array => contradiction
  | boolean =>
    let key := (call.entry file position .boolean ReadExpression.term).key
    change ((BooleanOperand.call key).evaluate evaluate state).map Value.boolean = some value at ran
    obtain ⟨b, evaluated, rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [BooleanOperand.evaluate, ite_eq_right (fun h => h (show key.kind = .boolean from rfl))] at evaluated
    obtain ⟨v, root, checked⟩ := Option.bind_eq_some_iff.mp evaluated
    cases v with
    | boolean flag =>
      change some flag = some b at checked
      cases checked
      exact root
    | integer | array => contradiction

/-- A tagged output contributes exactly one getter. Its arguments are
evaluated on the running state, after earlier output writes. -/
inductive OutputVisit (file : OriginalFile) (frame : ParserState) (p : Prefix)
    (layout : FrameLayout) (before : Frame) (s : Statements.Runtime) (value : Value) :
    OrdinaryOutputs.Row → List Visit → Prop
  | scalar {row} : OutputVisit file frame p layout before s value ⟨row, false⟩ []
  | getter {row : OutputPrefix.Row} {id args}
      (key : Key) (root : row.input.value.term.calls = [key]) (callee : key.callee = .packageFunction id)
      (ran : Evaluated (expressionActualOps (callerAt (procedurePrefixContext frame 0)))
        row.input.value.nested (p.bodies before) (s.state layout) key args value) :
      OutputVisit file frame p layout before s value ⟨row, true⟩ [.getter id before args value]

/-- The sequential prefix uses the same destination binding as the
executable. No arbitrary intermediate state or output value is allowed. -/
inductive OutputOrder (file : OriginalFile) (frame : ParserState) (p : Prefix)
    (layout : FrameLayout) (before : Frame) :
    List OrdinaryOutputs.Row → Statements.Runtime → Statements.Runtime → List Visit → Prop
  | nil (s) : OutputOrder file frame p layout before [] s s []
  | cons {row : OrdinaryOutputs.Row} {rows s out value first later}
      (ran : row.original.valueIn frame 0 (p.bodies before) (s.state layout) = some value)
      (head : OutputVisit file frame p layout before s value row first)
      (tail : OutputOrder file frame p layout before rows
        (OutputPrefix.writeLocal s (ControlNative.PackageBody.outputCell row.original) value) out later) :
      OutputOrder file frame p layout before (row :: rows) s out (first ++ later)

theorem output_step {file catalog static formal curr next v acquired}
    (step : OrdinaryOutputs.OutputAt file catalog static formal curr next v acquired)
    {frame p layout before state value info caller} {schema : StateSchema} {lib : RoutineLibrary}
    (typed : catalog.library.Typed) (fits : schema.Fits before)
    (edges : Locking.ExpressionEdges info caller v.value)
    (ran : OutputPrefix.Row.valueIn frame 0 (Prefix.bodies p before)
      ⟨curr.frame, ControlNative.PackageBody.outputFormal formal, v⟩
      (Statements.Runtime.state state layout) = some value) :
    ∃ events, OutputVisit file frame p layout before state value
      ⟨⟨curr.frame, ControlNative.PackageBody.outputFormal formal, v⟩, acquired⟩ events ∧
      ∀ visit ∈ events, Reached p lib schema catalog.library.protectedRoutineCount info caller visit := by
  cases step.valueSource with
  | scalar => exact ⟨[], .scalar, by simp⟩
  | @getter call read _ =>
    have source := (Getter.read_iff (fixedAfter_result_bound _ _ ":=" false (by decide))).mp read
    obtain ⟨id, callee, edge, positive, protectedSlot⟩ := getter_edge source typed edges
    let pos := ControlNative.PackageBody.outputStart file.prefixBytes curr
    let expr := call.materialize file pos formal.kind
    change expr.term.evaluate (evaluateAt (expressionActualOps (callerAt (procedurePrefixContext frame 0)))
      expr.nested (p.bodies before)) (state.state layout) = some value at ran
    obtain ⟨args, actual⟩ := evaluated (output_value (call := call) (file := file) (position := pos)
      (kind := formal.kind) ran)
    obtain ⟨_, found, inputs, returned⟩ := actual.getter callee positive
    refine ⟨[.getter id before args value], .getter _ ?_ callee actual, ?_⟩
    · change expr.term.calls = [(call.entry file pos formal.kind ReadExpression.term).key]
      unfold expr
      cases formal.kind <;> rfl
    · intro visit member
      cases List.mem_singleton.mp member
      exact .getter edge positive protectedSlot fits found inputs returned

theorem output_order {file original catalog static indices curr rows final}
    (source : OutputsAt file original catalog static indices curr rows final)
    {frame p layout before state out info caller} {schema : StateSchema} {lib : RoutineLibrary}
    (typed : catalog.library.Typed) (fits : schema.Fits before)
    (edges : ∀ row ∈ rows.map OrdinaryOutputs.Row.original, Locking.ExpressionEdges info caller row.input.value)
    (ran : OutputPrefix.execute frame 0 (Prefix.bodies p before) layout ControlNative.PackageBody.outputCell
      (rows.map OrdinaryOutputs.Row.original) state = some out) :
    ∃ events, OutputOrder file frame p layout before rows state out events ∧
      ∀ visit ∈ events, Reached p lib schema catalog.library.protectedRoutineCount info caller visit := by
  induction source generalizing state with
  | nil =>
    change some state = some out at ran
    cases ran
    exact ⟨[], .nil _, by simp⟩
  | skip _ _ ih => exact ih edges ran
  | add step _ ih =>
    rw [List.map_cons, OutputPrefix.execute] at ran
    obtain ⟨value, evaluated, later⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨first, one, reached⟩ := output_step (lib := lib) step typed fits
      (edges _ List.mem_cons_self) evaluated
    obtain ⟨back, tail, rest⟩ := ih (fun row member => edges row (List.mem_cons_of_mem _ member)) later
    exact ⟨_, .cons evaluated one tail, fun v member => (List.mem_append.mp member).elim (reached v) (rest v)⟩

end Silver.Packages.ProtectedObjects.EnvironmentTrace
