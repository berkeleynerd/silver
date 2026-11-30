module

public import Silver.PredicateStringActualExecution

@[expose] public section

namespace Silver.Applications
open Bindings Compose Predicate PathFacts

/-- Each String-range occurrence uses the same path and length summary in the
original application's inventory. Its endpoint certificate also carries the
actual final String declaration count. -/
def StringPathBounds (inventory : List Predicate.Check) (names : Compose.BindingEnvironment)
    (checks : List Predicate.Obligation) : Prop :=
  ∀ context summary, .stringRange context summary ∈ checks →
    let certificate : StringBoundsObligation := ⟨names.length, .path context summary⟩
    Predicate.Check.path (.stringRange context summary) ∈ inventory ∧
      (Predicate.Check.stringBounds certificate).Refines (.path (.stringRange context summary)) ∧
      certificate.Valid

theorem StringPathBounds.of_checks {inventory : List Predicate.Check} {names : Compose.BindingEnvironment}
    {checks : List Predicate.Obligation} (count : names.length ≤ maxBindings)
    (included : ∀ check ∈ checks, Predicate.Check.path check ∈ inventory)
    (discharged : ∀ check ∈ checks, check.discharge = true) : StringPathBounds inventory names checks := by
  intro context summary member
  have refined : (Predicate.Check.stringBounds ⟨names.length, .path context summary⟩).Refines
      (.path (.stringRange context summary)) := ⟨count, rfl⟩
  exact ⟨included _ member, refined, Predicate.Check.fragment_valid
    (Predicate.Check.fragment_of_refines refined (discharged _ member))⟩

private theorem expression_bounds_from_path {inventory : List Predicate.Check}
    {names : Compose.BindingEnvironment} {checks : List Predicate.Obligation}
    {expression : Expression} {flow : Flow} {summary : LengthSummary} {values : Values} {input : Source}
    {integers : Integer.Store} {valid rejected : Bool}
    (paths : StringPathBounds inventory names checks) (member : .stringRange flow.path summary ∈ checks)
    (metadata : NamesBoundsValid names) (state : Fits names.shape input values)
    (origin : expression.BoundsOrigin names) (safe : expression.RuntimeSafe values input integers)
    (known : expression.inferLength names.shape flow.scalars = some summary)
    (allowed : flow.Allows valid input.length rejected integers) :
    expression.ObjectBoundsSafe names values input integers := by
  apply StringBoundsObligation.expression_safe (paths _ _ member).2.2 (Nat.le_refl _)
    metadata state origin safe
  exact ⟨allowed.1, _, (Expression.inferLength_sound known state allowed.2).1, Nat.le_refl _⟩

theorem condition_bounds_from_paths {inventory : List Predicate.Check} {condition : Condition}
    {names : Compose.BindingEnvironment} {hasArguments : Bool} {analysis : Integer.Analysis}
    {flow : Flow} {integers : Integer.Store} {values : Values} {input : Source}
    {valid rejected : Bool} {booleanAnalysis : Boolean.Analysis} {booleans : Boolean.Store}
    (metadata : NamesBoundsValid names) (strings : Fits names.shape input values)
    (origin : condition.BoundsOrigin names)
    (readable : condition.Readable hasArguments names.shape booleanAnalysis)
    (allowed : flow.Allows valid input.length rejected integers)
    (checked : condition.checkBounds names.shape analysis flow booleanAnalysis = true)
    (paths : StringPathBounds inventory names (condition.obligations names.shape analysis flow booleanAnalysis)) :
    condition.ObjectBoundsSafe names values input valid integers booleans := by
  induction condition generalizing flow with
  | stringCompare unequal left right =>
    simp only [Condition.checkBounds] at checked
    split at checked
    · rename_i a b leftKnown rightKnown
      obtain ⟨leftChecked, rightChecked⟩ := Bool.and_eq_true_iff.mp checked
      constructor
      · exact expression_bounds_from_path paths (by simp [Condition.obligations, leftKnown, rightKnown])
          metadata strings origin.1 (expression_safe_on_path leftKnown strings allowed.2 allowed.1 leftChecked)
          leftKnown allowed
      · exact expression_bounds_from_path paths (by simp [Condition.obligations, leftKnown, rightKnown])
          metadata strings origin.2 (expression_safe_on_path rightKnown strings allowed.2 allowed.1 rightChecked)
          rightKnown allowed
    · contradiction
  | parenthesized inner ih | negated inner ih => exact ih origin readable allowed checked paths
  | andThen left right ihl ihr | orElse left right ihl ihr =>
    obtain ⟨leftChecked, rightChecked⟩ := Bool.and_eq_true_iff.mp checked
    refine ⟨ihl origin.1 readable.1 allowed leftChecked
      (fun context summary member => paths context summary (List.mem_append_left _ member)), ?_⟩
    intro reached
    apply ihr origin.2 readable.2 _ rightChecked
      (fun context summary member => paths context summary (List.mem_append_right _ member))
    have next := left.refine_sound (analysis := analysis) (booleans := booleans) strings readable.1 allowed
    simpa only [reached] using next
  | eager operator left right ihl ihr | booleanCompare unequal left right ihl ihr =>
    obtain ⟨leftChecked, rightChecked⟩ := Bool.and_eq_true_iff.mp checked
    exact ⟨ihl origin.1 readable.1 allowed leftChecked
        (fun context summary member => paths context summary (List.mem_append_left _ member)),
      ihr origin.2 readable.2 allowed rightChecked
        (fun context summary member => paths context summary (List.mem_append_right _ member))⟩
  | lengthCompare | scalarCompare | characterCompare | inputValid | booleanLiteral | booleanName | booleanArrayRead => trivial

theorem simple_bounds_from_paths {inventory : List Predicate.Check} {names : Compose.BindingEnvironment}
    {flow : Flow} {item : Sequence.SimpleStatement} {values : Values} {input : Source}
    {integers : Integer.Store} {valid rejected : Bool}
    (metadata : NamesBoundsValid names) (origin : SimpleBoundsOrigin names item)
    (checked : checkSimple names.shape flow.path item flow.scalars = true)
    (state : Fits names.shape input values) (allowed : flow.Allows valid input.length rejected integers)
    (paths : StringPathBounds inventory names (simpleObligations names.shape flow.path item flow.scalars)) :
    SimpleObjectBoundsSafe names values input integers item := by
  cases item with
  | null => trivial
  | assign update =>
    have safe := assignment_checked_safe state allowed.2 allowed.1 checked
    simp only [checkSimple, checkAssignment] at checked
    split at checked
    · rename_i bound summary target known
      exact expression_bounds_from_path paths (by simp [simpleObligations, target, known])
        metadata state origin safe known allowed
    · contradiction
  | output expression | put expression =>
    simp only [checkSimple] at checked
    split at checked
    · rename_i summary known
      simp only [Bool.and_eq_true] at checked
      exact expression_bounds_from_path paths (by simp [simpleObligations, known]) metadata state origin
        (expression_safe_on_path known state allowed.2 allowed.1 checked.1) known allowed
    · contradiction

private theorem actuals_bounds_from_paths {inventory : List Predicate.Check} {names : Compose.BindingEnvironment}
    {analysis : Integer.Analysis} {flow : Flow} {booleans : Boolean.Analysis}
    {formals : List ScalarFunctions.ScalarType} {actuals : List ScalarFunctions.Actual}
    {values : Values} {input : Source} {valid rejected : Bool}
    {integers : Integer.Store} {flags : Boolean.Store} {hasArguments : Bool}
    (metadata : NamesBoundsValid names)
    (origin : ∀ actual ∈ actuals, CallActualBoundsOrigin names actual)
    (readable : ∀ actual ∈ actuals, actual.Readable hasArguments names.shape booleans)
    (checked : ScalarFunctions.checkActuals names.shape analysis flow booleans formals actuals = true)
    (state : Fits names.shape input values) (allowed : flow.Allows valid input.length rejected integers)
    (paths : StringPathBounds inventory names
      (actualsObligations names.shape analysis flow booleans formals actuals)) :
    ∀ actual ∈ actuals, CallActualObjectBoundsSafe names values input valid integers flags actual := by
  induction formals generalizing actuals with
  | nil => cases actuals <;> simp_all [ScalarFunctions.checkActuals]
  | cons formal formals ih =>
      cases actuals with
      | nil => simp [ScalarFunctions.checkActuals] at checked
      | cons actual actuals =>
          have checks := Bool.and_eq_true_iff.mp checked
          have firstPaths : StringPathBounds inventory names
              (actualObligations names.shape analysis flow booleans formal actual) :=
            fun context summary present => paths context summary (List.mem_append_left _ present)
          have first : CallActualObjectBoundsSafe names values input valid integers flags actual := by
            cases actual with
            | integer _ | array _ _ => trivial
            | boolean condition =>
                cases formal with
                | integer bounds | array domain => simp [ScalarFunctions.Actual.check] at checks
                | boolean =>
                    exact condition_bounds_from_paths metadata state (origin (.boolean condition) (by simp))
                      (readable (.boolean condition) (by simp)).2 allowed checks.1 firstPaths
          have rest := ih (fun other present => origin other (by simp [present]))
            (fun other present => readable other (by simp [present])) checks.2
            (fun context summary present => paths context summary (List.mem_append_right _ present))
          intro other present
          rcases List.mem_cons.mp present with rfl | present
          · exact first
          · exact rest other present

theorem call_bounds_from_paths {inventory : List Predicate.Check} {names : Compose.BindingEnvironment}
    {signatures : ScalarFunctions.Signatures} {analysis : Integer.Analysis} {flow : Flow}
    {booleans : Boolean.Analysis} {assignment : ScalarFunctions.Assignment}
    {values : Values} {input : Source} {valid rejected : Bool}
    {integers : Integer.Store} {flags : Boolean.Store} {hasArguments : Bool}
    (metadata : NamesBoundsValid names)
    (origin : CallBoundsOrigin names assignment.call)
    (readable : assignment.call.Readable hasArguments names.shape booleans)
    (checked : assignment.check signatures names.shape analysis flow booleans = true)
    (state : Fits names.shape input values) (allowed : flow.Allows valid input.length rejected integers)
    (paths : StringPathBounds inventory names
      (callObligations signatures names.shape analysis flow booleans assignment)) :
    CallObjectBoundsSafe names values input valid integers flags assignment.call := by
  obtain ⟨result, callChecked, _⟩ := assignment.check_success checked
  obtain ⟨signature, found, actualsChecked, _⟩ := assignment.call.check_success callChecked
  apply actuals_bounds_from_paths metadata origin readable actualsChecked state allowed
  intro context summary present
  apply paths context summary
  simp only [callObligations, found]
  exact List.mem_append_left _ present

theorem procedure_bounds_from_paths {inventory : List Predicate.Check} {names : Compose.BindingEnvironment}
    {signatures : ScalarProcedures.Signatures} {analysis : Integer.Analysis} {flow : Flow}
    {booleans : Boolean.Analysis} {call : ScalarProcedures.Call}
    {values : Values} {input : Source} {valid rejected : Bool}
    {integers : Integer.Store} {flags : Boolean.Store} {hasArguments : Bool}
    (metadata : NamesBoundsValid names)
    (origin : ProcedureCallBoundsOrigin names call)
    (readable : call.Readable hasArguments names.shape booleans)
    (checked : call.check signatures names.shape analysis flow booleans = true)
    (state : Fits names.shape input values) (allowed : flow.Allows valid input.length rejected integers)
    (paths : StringPathBounds inventory names
      (procedureCallObligations signatures names.shape analysis flow booleans call)) :
    ProcedureCallObjectBoundsSafe names values input valid integers flags call := by
  obtain ⟨resolved, found, _, inputChecked, _⟩ := call.check_success checked
  have bound := (call.resolve_success found).2
  have inputOrigin : ∀ actual ∈ resolved.actuals.inputs, CallActualBoundsOrigin names actual := by
    refine ScalarProcedures.bindActuals_inputs_property
      (property := CallActualBoundsOrigin names) ?_ ?_ bound
    · intro value present
      exact origin (.value value) present
    · intro target _
      cases target <;> trivial
  have inputReadable := ScalarProcedures.bindActuals_inputs_readable readable bound
  have safe := actuals_bounds_from_paths (flags := flags) metadata inputOrigin inputReadable inputChecked state allowed
    (fun context summary present => paths context summary (by
      simp only [procedureCallObligations, found]
      exact List.mem_append_left _ present))
  intro actual present
  cases actual with
  | value value => exact safe value (ScalarProcedures.bindActuals_value_mem bound present)
  | target _ => trivial

end Silver.Applications
