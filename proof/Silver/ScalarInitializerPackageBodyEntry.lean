module

public import Silver.ScalarInitializerPackageSeedInvocation
public import Silver.ScalarCallStatementRuntime

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.PackagePhysical
open Occurrence Compose Predicate Packages ApplicationPackageFrameLayout ApplicationPackageObjectRows

/-- Widening a mutable native row preserves every value of its captured
initializer interval. Constants retain their actual captured interval. -/
theorem body_ranges_fit {names : ScalarExpression.Environment} {values : Integer.Store}
    (ready : ScalarMetadata.HeaderReady names)
    (captured : Integer.Fits (ScalarExpression.ranges names) values) :
    Integer.Fits (ScalarExpression.ranges (ScalarExpression.bodyEnvironment names)) values := by
  intro i bounds found
  by_cases active : 0 < i ∧ i ≤ names.length
  · have value := captured i (ScalarExpression.binding names i).bounds
      (by simp only [ScalarExpression.ranges, ite_eq_left active])
    have declared := (ready.binding i active.1 active.2).2
    simp only [ScalarExpression.ranges, ScalarExpression.bodyEnvironment_length, ite_eq_left active,
      ScalarExpression.bodyEnvironment_binding, Option.some.injEq] at found
    subst bounds
    cases mutable : (ScalarExpression.binding names i).mutable with
    | false => simpa only [ScalarExpression.bodyBinding, mutable, Bool.false_eq_true, ↓reduceIte] using value
    | true =>
      simp only [ScalarExpression.bodyBinding, mutable, ↓reduceIte]
      exact ⟨Int.le_trans (declared mutable).1 value.1, Int.le_trans value.2 (declared mutable).2⟩
  · simp only [ScalarExpression.ranges, ScalarExpression.bodyEnvironment_length, ite_eq_right active,
      reduceCtorEq] at found

/-- Context_Of widens scalar ranges without changing defining-byte addresses.
Declaration_Count and the initializer self mask have no role in that layout. -/
theorem body_layout (bound : Nat) (info : PackageBindings.Metadata) (scan : ScanResult) (count : Nat) :
    layout bound info {contextOf scan with declarationCount := count} =
      layout bound info (initializationContext scan.state 0 0) := by
  change FrameLayout.mk (slotAddress bound info .integer (scalarRows (contextOf scan)))
      (slotAddress bound info .boolean (booleanRows (contextOf scan))) = _
  rw [(context_rows scan).1, (context_rows scan).2]
  rfl

def runtime (globals : Frame) (stores : Stores) : Mixed.Statements.Runtime :=
  ⟨⟨globals, stores.frame⟩, fun i => (stores.texts i).bytes, [], true, []⟩

/-- A recovered local initialization supplies the actual body entry for this
invocation. The native Valid_State range clause justifies mutable widening;
no body execution or subsequent successful check is assumed. -/
theorem body_entry {bound info ctx state before globals stores}
    (stored : PackageStored.Stored bound info ctx (initializationContext state 0 0) before)
    (ready : ScalarMetadata.HeaderReady state.scalarNames)
    (tables : ApplicationPackageRoutineClosedFrames.Tables state)
    (entry : (packageInputs globals).Fits ctx) (fits : before.Fits (packageInputs globals) stores)
    (assigned : Bool) :
    let native := {contextOf ⟨state, assigned, false⟩ with declarationCount := 0}
    (runtime globals stores).Fits native (layout bound info native) ctx.schema
      (ExpressionFunctions.initialFlow native) := by
  dsimp only
  let scan : ScanResult := ⟨state, assigned, false⟩
  let native : ParseContext := {contextOf scan with declarationCount := 0}
  have shared : (⟨ctx.globalRanges, before.captured⟩ : SharedRanges).Fits ⟨globals, stores.frame⟩ :=
    ⟨entry.ranges, fits.captured⟩
  have captured := SharedRanges.view_fits shared (layout bound info (initializationContext state 0 0))
  rw [stored.ranges.view_eq stored.rangesBound] at captured
  have widened := body_ranges_fit ready captured
  have layoutEq := body_layout bound info scan 0
  have values : Integer.Fits native.analysis.declared
      ((runtime globals stores).shared.view (layout bound info native)).integers := by
    change Integer.Fits (ArrayBindings.viewRanges state.arrayNames.names [] false
      (ScalarExpression.ranges (ScalarExpression.bodyEnvironment state.scalarNames))) _
    rw [tables.arrayNames, layoutEq]
    exact widened
  have noArguments : native.hasArguments = false := by
    change decide (state.dynamicFirst ≠ 0) = false
    simp only [tables.dynamicFirst, ne_eq, not_true_eq_false, decide_false]
  refine ⟨entry.globals, values, ?_, ?_, by simp [runtime]⟩
  · change Bindings.Fits state.names.shape [] (fun i => (stores.texts i).bytes)
    rw [tables.names, empty_names_shape]
    intro i cell found
    cases found
  · rw [ExpressionFunctions.initialFlow_declared native noArguments rfl]
    exact ⟨entryContext_allows false, values⟩

end Silver.ScalarFunctions.Initializers.PackagePhysical
