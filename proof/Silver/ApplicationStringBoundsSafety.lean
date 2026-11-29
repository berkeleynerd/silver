module

public import Silver.ApplicationSafety
public import Silver.ApplicationStringBoundsExecution
public import Silver.ApplicationStringBoundsPaths

@[expose] public section

namespace Silver.Applications
open Bindings Compose Predicate PathFacts
open ScalarFunctions (Frame)

private theorem iterations_bounds_safe {schema : Packages.StateSchema} {shape : Shape}
    {ranges declared : Integer.Ranges} {context : Context} {input : Source} {valid rejected : Bool}
    {globals : Frame} {values : Values} {integers : Integer.Store} {booleans : Boolean.Store} {indices : List Int}
    {step : Frame → Values → Integer.Store → Boolean.Store → Int → Execution}
    {safe : Frame → Values → Integer.Store → Boolean.Store → Int → Prop}
    (steps : ∀ index ∈ indices, ∀ shared current scalars flags already,
      schema.Fits shared → Fits shape input current → context.Allows valid input.length already →
      Integer.Fits ranges scalars → Integer.Fits declared scalars →
      let next := step shared current scalars flags index
      safe shared current scalars flags index ∧ schema.Fits next.globals ∧ Fits shape input next.values ∧
        Integer.Fits ranges next.integers ∧ Integer.Fits declared next.integers)
    (globalsFit : schema.Fits globals) (state : Fits shape input values)
    (allowed : context.Allows valid input.length rejected) (scalarState : Integer.Fits ranges integers)
    (declaredState : Integer.Fits declared integers) :
    IterationsActualBoundsSafe step safe globals values integers booleans indices := by
  induction indices generalizing globals values integers booleans rejected with
  | nil => trivial
  | cons index rest ih =>
    obtain ⟨first, sharedFit, strings, scalars, within⟩ :=
      steps index List.mem_cons_self globals values integers booleans rejected globalsFit state allowed scalarState declaredState
    exact ⟨first, ih (fun item member => steps item (List.mem_cons_of_mem _ member)) sharedFit strings
      (allows_after_effects allowed (step globals values integers booleans index).effects) scalars within⟩

/-- Restoring a counted-loop or array-loop binder preserves the widened
pre-loop ranges. Readonly cells outside the binder follow package execution. -/
private theorem restored_body_ranges {environment : Environment} {globals : Frame}
    {shape : Shape} {analysis : Integer.Analysis} {ranges : Integer.Ranges} {index : Nat} {domain : Integer.Interval}
    {entry after : Flow} {booleanAnalysis : Boolean.Analysis} {body : List Predicate.Statement}
    {input : Source} {valid : Bool} {values : Values} {scalars : Integer.Store} {flags : Boolean.Store} {value : Int}
    (checked : Predicate.checkStatements shape (analysis.withIndex index domain) entry body booleanAnalysis
      environment.functionSignatures environment.procedureSignatures = some after)
    (current : Integer.Fits (analysis.widen ranges) scalars) (declared : Integer.Fits analysis.declared scalars)
    (next : Integer.Fits (analysis.withIndex index domain).declared
      (executeStatements environment globals input valid values body (Integer.put scalars index value) flags).integers) :
    let restored := Integer.restore scalars
      (executeStatements environment globals input valid values body (Integer.put scalars index value) flags).integers index
    Integer.Fits (analysis.widen ranges) restored ∧ Integer.Fits analysis.declared restored := by
  have restored := Integer.restore_fits declared next
  refine ⟨analysis.widen_closed current restored ?_, restored⟩
  intro other readonly
  by_cases same : other = index
  · subst other
    simp only [Integer.restore, Integer.put, ↓reduceIte]
  · have readBody : (analysis.withIndex index domain).mutable other = false := by
      simpa only [Integer.Analysis.withIndex, Integer.put, same, ↓reduceIte] using readonly
    have unchanged := statements_unchanged (environment := environment) (globals := globals)
      (input := input) (valid := valid) (values := values) (booleans := flags)
      (integers := Integer.put scalars index value) checked readBody
    simpa only [Integer.restore, Integer.put, same, ↓reduceIte] using unchanged

mutual
  theorem statement_actual_bounds {schema : Packages.StateSchema} {environment : Environment} {globals : Frame}
      {inventory : List Predicate.Check} {bounds : BoundsStore} {names : Compose.BindingEnvironment}
      {before after : Flow} {hasArguments : Bool} {analysis : Integer.Analysis} {booleanAnalysis : Boolean.Analysis}
      {integers : Integer.Store} {booleans : Boolean.Store} {item : Predicate.Statement}
      {input : Source} {values : Values} {valid rejected : Bool}
      (certified : environment.Valid schema) (globalsFit : schema.Fits globals)
      (compatible : bounds.Compatible names input) (metadata : NamesBoundsValid names) (origin : item.BoundsOrigin names)
      (wellFormed : item.WellFormed hasArguments names.shape booleanAnalysis)
      (checked : item.check names.shape analysis before booleanAnalysis environment.functionSignatures
        environment.procedureSignatures = some after)
      (state : Fits names.shape input values) (printable : Bindings.Printable input)
      (allowed : before.Allows valid input.length rejected integers) (declared : Integer.Fits analysis.declared integers)
      (paths : StringPathBounds inventory names
        (item.obligations names.shape analysis before booleanAnalysis environment.functionSignatures environment.procedureSignatures)) :
      StatementActualBoundsSafe environment globals bounds names input valid values item integers booleans := by
    cases item with
    | simple item =>
      simp only [Predicate.Statement.obligations] at paths
      simp only [Predicate.Statement.check] at checked
      split at checked
      · rename_i good
        simp only [StatementActualBoundsSafe]
        apply Predicate.statement_actualBoundsSafe compatible origin
        simp only [Predicate.Statement.BoundsOrigin] at origin
        simpa only [Predicate.Statement.ObjectBoundsSafe] using
          simple_bounds_from_paths metadata origin good state allowed paths
      · contradiction
    | scalarAssign | arrayAssign | reject =>
      simp only [StatementActualBoundsSafe, Predicate.Statement.ActualBoundsSafe]
    | callAssign update =>
      simp only [Predicate.Statement.BoundsOrigin] at origin
      simp only [Predicate.Statement.WellFormed] at wellFormed
      simp only [Predicate.Statement.obligations] at paths
      simp only [Predicate.Statement.check] at checked
      split at checked
      · rename_i good
        simp only [StatementActualBoundsSafe, Predicate.Statement.ActualBoundsSafe]
        exact call_actualBoundsSafe compatible origin
          (call_bounds_from_paths metadata origin wellFormed.2 good state allowed paths)
      · contradiction
    | procedureCall call =>
      simp only [Predicate.Statement.BoundsOrigin] at origin
      simp only [Predicate.Statement.WellFormed] at wellFormed
      simp only [Predicate.Statement.obligations] at paths
      simp only [Predicate.Statement.check] at checked
      split at checked
      · rename_i good
        simp only [StatementActualBoundsSafe, Predicate.Statement.ActualBoundsSafe]
        exact procedureCall_actualBoundsSafe compatible origin
          (procedure_bounds_from_paths metadata origin wellFormed good state allowed paths)
      · contradiction
    | booleanAssign update | booleanArrayAssign update =>
      simp only [Predicate.Statement.BoundsOrigin] at origin
      simp only [Predicate.Statement.WellFormed] at wellFormed
      simp only [Predicate.Statement.obligations] at paths
      simp only [Predicate.Statement.check] at checked
      split at checked
      · rename_i good
        simp only [StatementActualBoundsSafe, Predicate.Statement.ActualBoundsSafe]
        apply Condition.actualBoundsSafe compatible origin
        apply condition_bounds_from_paths metadata state origin wellFormed.2.2 allowed
        · first | exact (Bool.and_eq_true_iff.mp good).2 | exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp good).2).2
        · exact fun context summary member => paths context summary (List.mem_append_right _ member)
      · contradiction
    | choice condition yes no =>
      simp only [Predicate.Statement.obligations] at paths
      simp only [Predicate.Statement.WellFormed] at wellFormed
      simp only [Predicate.Statement.BoundsOrigin] at origin
      simp only [Predicate.Statement.check] at checked
      split at checked
      · rename_i bounded
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
        obtain ⟨afterYes, yesChecked, afterNo, noChecked, rfl⟩ := checked
        simp only [StatementActualBoundsSafe]
        refine ⟨Condition.actualBoundsSafe compatible origin.1
          (condition_bounds_from_paths metadata state origin.1 wellFormed.2.1 allowed bounded
            (fun context summary member => paths context summary (List.mem_append_left _ (List.mem_append_left _ member)))), ?_⟩
        have refined := condition.refine_sound (analysis := analysis) (booleans := booleans) state wellFormed.2.1 allowed
        cases outcome : condition.evaluate values input valid integers booleans with
        | true =>
          simp only [outcome] at refined
          simp only [↓reduceIte]
          exact statements_actual_bounds certified globalsFit compatible metadata origin.2.1 wellFormed.2.2.2.1
            yesChecked state printable refined declared (fun context summary member =>
              paths context summary (List.mem_append_left _ (List.mem_append_right _ member)))
        | false =>
          simp only [outcome] at refined
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact statements_actual_bounds certified globalsFit compatible metadata origin.2.2 wellFormed.2.2.2.2
            noChecked state printable refined declared
            (fun context summary member => paths context summary (List.mem_append_right _ member))
      · contradiction
    | forLoop index reverse lower upper body =>
      simp only [Predicate.Statement.obligations] at paths
      simp only [Predicate.Statement.BoundsOrigin] at origin
      simp only [Predicate.Statement.WellFormed] at wellFormed
      simp only [Predicate.Statement.check, Option.bind_eq_some_iff, Option.map_eq_some_iff] at checked
      obtain ⟨a, lowerFound, b, upperFound, bodyAfter, bodyChecked, rfl⟩ := checked
      have lowWithin := (Integer.Expr.infer_sound lowerFound allowed.2).1
      have highWithin := (Integer.Expr.infer_sound upperFound allowed.2).1
      have bodyPaths : StringPathBounds inventory names
          (statementsObligations names.shape (analysis.withIndex index (Integer.loopBounds a b))
            (loopEntry analysis before index (Integer.loopBounds a b)) body booleanAnalysis
            environment.functionSignatures environment.procedureSignatures) := by
        intro context summary member
        apply paths context summary
        simpa only [Predicate.Statement.obligations, lowerFound, upperFound] using List.mem_append_right
          ((lower.obligations before.scalars ++ upper.obligations before.scalars).map Obligation.scalar) member
      simp only [StatementActualBoundsSafe]
      apply iterations_bounds_safe (ranges := analysis.widen before.scalars) (declared := analysis.declared)
        (context := before.path) _ globalsFit state allowed.1 (analysis.widen_fits allowed.2 declared) declared
      intro value member shared current scalars flags already sharedFit currentState currentAllowed currentScalars currentDeclared
      have within := Integer.loopBounds_contains lowWithin highWithin (Integer.iterationValues_contains member)
      have bodyAllowed : (loopEntry analysis before index (Integer.loopBounds a b)).Allows
          valid input.length already (Integer.put scalars index value) := by
        refine ⟨?_, Integer.put_fits currentScalars within⟩
        simpa only [loopEntry, loopContext, Integer.Interval.contains_nonempty within, Bool.false_eq_true, ↓reduceIte]
          using currentAllowed
      have sound := statements_execution_sound certified sharedFit (booleans := flags) wellFormed.2.2 bodyChecked
        currentState printable bodyAllowed (Integer.put_fits currentDeclared within)
      have restored := restored_body_ranges (environment := environment) (globals := shared) (value := value)
        bodyChecked currentScalars currentDeclared sound.declared
      exact ⟨statements_actual_bounds certified sharedFit compatible metadata origin wellFormed.2.2 bodyChecked
        currentState printable bodyAllowed (Integer.put_fits currentDeclared within) bodyPaths,
        sound.globals, sound.state, restored.1, restored.2⟩
    | arrayLoop index reverse array body =>
      simp only [Predicate.Statement.obligations] at paths
      simp only [Predicate.Statement.BoundsOrigin] at origin
      simp only [Predicate.Statement.WellFormed] at wellFormed
      simp only [Predicate.Statement.check] at checked
      split at checked
      · rename_i ready
        have properties := (arrayLoopReady_iff analysis before index array).mp (Bool.and_eq_true_iff.mp ready).1
        simp only [Option.map_eq_some_iff] at checked
        obtain ⟨bodyAfter, bodyChecked, rfl⟩ := checked
        simp only [StatementActualBoundsSafe]
        apply iterations_bounds_safe (ranges := analysis.widen before.scalars) (declared := analysis.declared)
          (context := before.path) _ globalsFit state allowed.1 (analysis.widen_fits allowed.2 declared) declared
        intro component member shared current scalars flags already sharedFit currentState currentAllowed currentScalars currentDeclared
        have inside : array.bounds.Contains component := Integer.iterationValues_contains member
        have within := currentDeclared _ _ (properties.2.2.2.1 component inside)
        have bodyAllowed : (arrayLoopEntry analysis before index array.componentBounds).Allows
            valid input.length already (Integer.put scalars index (array.project scalars component)) :=
          ⟨currentAllowed, Integer.put_fits currentScalars within⟩
        have sound := statements_execution_sound certified sharedFit (booleans := flags) wellFormed.2.2 bodyChecked
          currentState printable bodyAllowed (Integer.put_fits currentDeclared within)
        have restored := restored_body_ranges (environment := environment) (globals := shared)
          (value := array.project scalars component) bodyChecked currentScalars currentDeclared sound.declared
        exact ⟨statements_actual_bounds certified sharedFit compatible metadata origin wellFormed.2.2 bodyChecked
          currentState printable bodyAllowed (Integer.put_fits currentDeclared within)
          (fun context summary member => paths context summary (List.mem_append_right _ member)),
          sound.globals, sound.state, restored.1, restored.2⟩
      · contradiction
  termination_by sizeOf item

  theorem statements_actual_bounds {schema : Packages.StateSchema} {environment : Environment} {globals : Frame}
      {inventory : List Predicate.Check} {bounds : BoundsStore} {names : Compose.BindingEnvironment}
      {before after : Flow} {hasArguments : Bool} {analysis : Integer.Analysis} {booleanAnalysis : Boolean.Analysis}
      {integers : Integer.Store} {booleans : Boolean.Store} {items : List Predicate.Statement}
      {input : Source} {values : Values} {valid rejected : Bool}
      (certified : environment.Valid schema) (globalsFit : schema.Fits globals)
      (compatible : bounds.Compatible names input) (metadata : NamesBoundsValid names) (origin : StatementsBoundsOrigin names items)
      (wellFormed : StatementsWellFormed hasArguments names.shape items booleanAnalysis)
      (checked : Predicate.checkStatements names.shape analysis before items booleanAnalysis environment.functionSignatures
        environment.procedureSignatures = some after)
      (state : Fits names.shape input values) (printable : Bindings.Printable input)
      (allowed : before.Allows valid input.length rejected integers) (declared : Integer.Fits analysis.declared integers)
      (paths : StringPathBounds inventory names
        (statementsObligations names.shape analysis before items booleanAnalysis environment.functionSignatures
          environment.procedureSignatures)) :
      StatementsActualBoundsSafe environment globals bounds names input valid values items integers booleans := by
    cases items with
    | nil => simp only [StatementsActualBoundsSafe]
    | cons item rest =>
      simp only [StatementsBoundsOrigin] at origin
      simp only [StatementsWellFormed] at wellFormed
      simp only [Predicate.checkStatements, Option.bind_eq_some_iff] at checked
      obtain ⟨middle, firstChecked, restChecked⟩ := checked
      have first := statement_execution_sound certified globalsFit (booleans := booleans) wellFormed.1 firstChecked
        state printable allowed declared
      simp only [statementsObligations, firstChecked] at paths
      simp only [StatementsActualBoundsSafe]
      refine ⟨statement_actual_bounds certified globalsFit compatible metadata origin.1 wellFormed.1
        firstChecked state printable allowed declared
        (fun context summary member => paths context summary (List.mem_append_left _ member)), ?_⟩
      exact statements_actual_bounds certified first.globals compatible metadata origin.2 wellFormed.2 restChecked
        first.state printable ⟨first.next, first.scalars⟩ first.declared
        (fun context summary member => paths context summary (List.mem_append_right _ member))
  termination_by sizeOf items
end

end Silver.Applications
