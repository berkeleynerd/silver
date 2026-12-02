module

public import Silver.ScalarControlPackageLayout
public import Silver.ScalarControlPackageOutputInvocation

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
open Compose Predicate Packages PackageBindings ApplicationPackageFrameLayout ApplicationPackageObjectRows ApplicationPackageFormalStorage
open ApplicationPackageInitializers ExpressionFunctions Initializers Initializers.PackageFlags

/-- Read each widened scalar row at the defining address that survives table compaction. -/
private def RowValues (info : Metadata) (s : SharedState) (names : ScalarExpression.Environment) : Prop :=
  ∀ row ∈ names, row.bounds.Contains (s.integer (rowAddress info .integer (scalarReference row)))

private theorem value_slot {ctx : ParseContext} {index : Nat} (active : index < ctx.scalarNames.length)
    (s : SharedState) (bound : Nat) (info : Metadata) :
    (s.view (layout bound info ctx)).integers (index + 1) =
      s.integer (rowAddress info .integer (scalarReference ctx.scalarNames[index])) := by
  change s.integer (slotAddress bound info .integer (scalarRows ctx) (index + 1)) = _
  have live : 0 < index + 1 ∧ index + 1 ≤ (scalarRows ctx).length := by
    simp only [scalarRows, List.length_map]; omega
  rw [slotAddress, ite_eq_left live]
  simp only [Nat.add_one_sub_one, scalarRows,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem active, Option.map_some, Option.getD_some]
  rfl

private theorem fits_rows (bound : Nat) (ctx : ParseContext) (info : Metadata) (s : SharedState) :
    Integer.Fits (ScalarExpression.ranges ctx.scalarNames) (s.view (layout bound info ctx)).integers ↔
      RowValues info s ctx.scalarNames := by
  constructor
  · intro fits row member
    obtain ⟨i, active, rfl⟩ := List.mem_iff_getElem.mp member
    have live : 0 < i + 1 ∧ i + 1 ≤ ctx.scalarNames.length := by omega
    rw [← value_slot active s bound info]
    apply fits
    simp only [ScalarExpression.ranges, ite_eq_left live, ScalarExpression.binding, Nat.add_one_sub_one,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem active, Option.getD_some]
  · intro rows i bounds found
    by_cases live : 0 < i ∧ i ≤ ctx.scalarNames.length
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt live.1)
      have active : j < ctx.scalarNames.length := by omega
      simp only [ScalarExpression.ranges, ite_eq_left live, ScalarExpression.binding, Nat.add_one_sub_one,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem active, Option.getD_some, Option.some.injEq] at found
      rw [← found, value_slot active s bound info]
      exact rows _ (List.getElem_mem active)
    · simp only [ScalarExpression.ranges, ite_eq_right live, reduceCtorEq] at found

private theorem bound_ranges (formals : List Formal) {values : List ScalarFunctions.Value}
    (fit : ArgumentsFit (formals.map Formal.domain) values) (ranges : Integer.Ranges) (frame : ScalarFunctions.Frame)
    (prior : Integer.Fits ranges frame.integers) :
    Integer.Fits (inputRangesFrom ranges (formals.map formalInput)) (bindInputs frame (formals.map formalInput) values).integers := by
  induction formals generalizing ranges frame values with
  | nil => exact prior
  | cons f rest ih =>
    cases values with
    | nil => contradiction
    | cons v vs =>
      have kind : CellDomain (formalInput f).target f.domain := by cases flag : f.kind <;> simp only [formalInput, Formal.domain, flag, CellDomain]
      exact ih fit.2 _ _ (extendRanges_fits kind prior fit.1)

private theorem bind_rows {info : Metadata} {formals : List Formal} {before after : ParserState}
    (scope : LocalFrame info.states formals before) (installed : Stored before after formals)
    (s : SharedState) {values : List ScalarFunctions.Value} (fit : ArgumentsFit (formals.map Formal.domain) values)
    (prior : RowValues info s (ScalarExpression.bodyEnvironment before.scalarNames)) :
    RowValues info {s with locals := bindInputs s.locals (formals.map formalInput) values}
      (ScalarExpression.bodyEnvironment after.scalarNames) := by
  let bindings := formals.map formalInput
  have distinct : (bindings.map InputBinding.target).Nodup := by
    change List.Pairwise (fun a b : Cell => a ≠ b) _
    simp only [bindings, List.map_map, List.pairwise_map]
    have order : formals.Pairwise (fun a b => a.bodyName.first < b.bodyName.first) := by
      simpa only [OrderedRows, references, List.pairwise_map, reference] using scope.outputOrder
    apply order.imp
    intro a b lt equal
    exact Nat.ne_of_lt lt (by simpa only [Function.comp_apply, formalInput_identity] using congrArg cellIndex equal)
  have fitted := bound_ranges formals fit Integer.emptyRanges s.locals (Integer.empty_fits _)
  intro row member
  obtain ⟨old, saved, rfl⟩ := List.mem_map.mp member
  rw [installed.integers] at saved
  rcases List.mem_append.mp saved with earlier | output
  · let row := ScalarExpression.bodyBinding old
    have value : row.bounds.Contains (s.integer (rowAddress info .integer (scalarReference row))) :=
      prior _ (List.mem_map_of_mem earlier)
    change row.bounds.Contains (SharedState.integer _ (rowAddress info .integer (scalarReference row)))
    cases which : stateIndex info .integer (scalarReference row) with
    | some id => simpa only [rowAddress, which, SharedState.integer] using value
    | none =>
      have apart : (.integer row.first : Cell) ∉ bindings.map InputBinding.target := by
        intro present
        obtain ⟨binding, selected, equal⟩ := List.mem_map.mp present
        obtain ⟨f, included, rfl⟩ := List.mem_map.mp selected
        have positions := congrArg cellIndex equal
        rw [formalInput_identity] at positions
        exact scope.scalarApart _ (List.mem_map_of_mem earlier) f included positions.symm
      have kept := bindInputs_changes bindings values s.locals (.integer row.first) apart
      have equal := ScalarFunctions.Value.integer.inj kept
      change (bindInputs s.locals bindings values).integers row.first = s.locals.integers row.first at equal
      rw [rowAddress, which] at value ⊢
      change row.bounds.Contains ((bindInputs s.locals bindings values).integers row.first)
      rw [equal]
      exact value
  · obtain ⟨f, included, selected⟩ := List.mem_filterMap.mp output
    cases kind : f.kind with
    | boolean => simp only [scalar, kind, reduceCtorEq, ite_false, reduceCtorEq] at selected
    | integer =>
      simp only [scalar, kind, ite_true, Option.some.injEq] at selected
      subst old
      have localName : rowAddress info .integer (reference f.bodyName) = .local f.bodyName.first := by
        cases id : stateIndex info .integer (reference f.bodyName) with
        | none => rw [rowAddress, id]; rfl
        | some i =>
          have fields := stateIndex_some id
          exact False.elim (scope.distinctStates f included _ (info.stateAt_mem _ fields.1 fields.2.1) fields.2.2.2.2.1.symm)
      have selectedRange := inputRangesFrom_selected (bindings := bindings) (binding := formalInput f) (identity := f.bodyName.first) (bounds := f.bounds) distinct
        (List.mem_map_of_mem included) (by simp only [formalInput, kind]) (by simp only [formalInput, Formal.domain, kind]) Integer.emptyRanges
      have contained := fitted f.bodyName.first f.bounds selectedRange
      simp only [ScalarExpression.bodyBinding, ite_self]
      change f.bounds.Contains (SharedState.integer _ (rowAddress info .integer (reference f.bodyName)))
      rw [localName]
      exact contained

/-- The RHS list is complete before any output-only value enters local storage. -/
def bindOutputs (formals : List Formal) (values : List ScalarFunctions.Value) (s : Statements.Runtime) : Statements.Runtime :=
  {s with shared := {s.shared with locals := bindInputs s.shared.locals (formals.map formalInput) values}}

private theorem declared_ranges (s : ApplicationPackageBodies.InitializationFrame)
    (empty : s.frame.arrayNames.names = []) :
    (context s).analysis.declared = ScalarExpression.ranges (context s).scalarNames := by
  change ArrayBindings.viewRanges s.frame.arrayNames.names [] false
    (ScalarExpression.ranges (ScalarExpression.bodyEnvironment s.frame.scalarNames)) = _
  rw [empty]; rfl

private theorem no_arguments {s : ApplicationPackageBodies.InitializationFrame} (closed : s.frame.dynamicFirst = 0) :
    (context s).hasArguments = false := by
  change decide (s.frame.dynamicFirst ≠ 0) = false
  rw [closed]; rfl

/-- Insert the checked values at their original defining bytes. Integers
already present retain the view they had at RHS evaluation, including private
state and locals compacted by Hide_Outer. Appended Integers satisfy the full
formal bounds; Boolean writes use separate local storage. -/
theorem bindOutputs_fits {bound : Nat} {info : Metadata} {schema : StateSchema} {formals : List Formal}
    {before after : ApplicationPackageBodies.InitializationFrame}
    (names : LocalFrame info.states formals before.frame)
    (stored : Stored before.frame after.frame formals)
    (fromClosed : ApplicationPackageRoutineClosedFrames.Closed before.frame)
    (toClosed : ApplicationPackageRoutineClosedFrames.Closed after.frame)
    {s : Statements.Runtime} (fits : s.Fits (context before) (layout bound info (context before)) schema (initialFlow (context before)))
    {values : List ScalarFunctions.Value} (typed : ArgumentsFit (formals.map Formal.domain) values) :
    (bindOutputs formals values s).Fits (context after) (layout bound info (context after)) schema (initialFlow (context after)) := by
  have earlier := fits.declared
  rw [declared_ranges before fromClosed.arrayNames] at earlier
  have rows := (fits_rows bound (context before) info s.shared).mp earlier
  have later := bind_rows names stored s.shared typed rows
  have final := (fits_rows bound (context after) info (bindOutputs formals values s).shared).mpr later
  rw [← declared_ranges after toClosed.arrayNames] at final
  have allowed := fits.allowed
  rw [initialFlow_declared _ (no_arguments fromClosed.dynamicFirst) rfl] at allowed
  refine ⟨fits.globals, final, ?_, ?_, fits.effects⟩
  · change Bindings.Fits after.frame.names.shape s.input s.values
    rw [toClosed.names, ← fromClosed.names]
    exact fits.strings
  · rw [initialFlow_declared _ (no_arguments toClosed.dynamicFirst) rfl]
    exact ⟨allowed.1, final⟩

end Silver.ScalarFunctions.Occurrence.Mixed.ControlNative.PackageBody
