module

public import Silver.PackageEffectSummaries
public import Silver.ApplicationPackageSourceEffects
public import Silver.ApplicationPackageProcedureEffects
public import Silver.ApplicationPackageBasicEffects
public import Silver.ApplicationPackageInheritedEffects
public import Silver.ApplicationPackageRecursiveEffects
public import Silver.ApplicationPackageRoutineSourceChecking

@[expose] public section

/-! Original routine source supplies inferred effect membership in the native
footer summary. The conservative summary remains at its original identity. -/
namespace Silver.ApplicationPackageRoutineEffects
open Compose Predicate Packages Packages.EffectSummaries ApplicationPackages
open ApplicationPackageBodies ApplicationPackageBodies.Recursive ApplicationPackageBodies.SourceSyntax
open ApplicationPackageRoutineSources ApplicationPackageRoutineResults

export Packages.EffectSummaries
  (Included execute_local_summary append_respects_summary append_local_summary)

private theorem function_arguments_scalar {text context input info frame slots values}
    (source : Basic.FunctionArgumentsAt text context input info frame slots values)
    (closed : ClosedFunctionContext context.model) :
    values.all (fun v => ScalarFunctions.frameActual [] v context.model.procedureEffects) = true := by
  induction source with
  | nil => rfl
  | cons value rest ih =>
      rw [List.all_cons]
      exact Bool.and_eq_true_iff.mpr ⟨actual_source_scalar closed value, ih⟩

private theorem procedure_arguments_scalar {text context input info frame slots values}
    (source : Basic.ProcedureArgumentsAt text context input info frame slots values)
    (closed : ClosedFunctionContext context.model) :
    values.all (fun v => ScalarProcedures.frameActual [] v context.model.procedureEffects) = true := by
  induction source with
  | nil => rfl
  | value _ value rest ih =>
      rw [List.all_cons]
      exact Bool.and_eq_true_iff.mpr ⟨actual_source_scalar closed value, ih⟩
  | target mode target after rest ih =>
      rw [List.all_cons]
      exact Bool.and_eq_true_iff.mpr ⟨rfl, ih⟩

theorem basic_scalar {calls names source result item}
    (original : BasicCodeAt calls names source result item)
    (closed : ClosedFunctionContext source.context)
    (functions : source.catalog = {}) (procedures : source.procedures = {}) :
    ScalarProcedures.frameStatement [] item source.context.procedureEffects = true := by
  cases original with
  | inherited selected returned reading =>
      rw [functions, procedures] at reading
      have primitive := reading.empty_primitive
      have shape := basic_source_scalar closed primitive
      cases primitive.payload <;>
        simp only [SourceStatement.lower, ScalarFunctions.frameStatement,
          ScalarProcedures.frameStatement] at shape ⊢ <;>
        exact shape.2
  | functionCall same selected returned reading =>
      obtain ⟨_, frame, entries, native, arguments⟩ := reading
      have nativeClosed := same.symm ▸ closed
      simpa only [ScalarProcedures.frameStatement, same] using
        function_arguments_scalar arguments nativeClosed
  | procedureCall same selected returned reading =>
      obtain ⟨_, frame, entries, native, arguments⟩ := reading
      have nativeClosed := same.symm ▸ closed
      simpa only [ScalarProcedures.frameStatement, same] using
        procedure_arguments_scalar arguments nativeClosed

private theorem scalars_append (validityAllowed : Bool) (first second : List Predicate.Statement) :
    ScalarProcedures.frameStatements [] (first ++ second) validityAllowed =
      (ScalarProcedures.frameStatements [] first validityAllowed && ScalarProcedures.frameStatements [] second validityAllowed) := by
  induction first with
  | nil => simp only [List.nil_append, ScalarProcedures.frameStatements, Bool.true_and]
  | cons head tail ih =>
      simp only [List.cons_append,
        ScalarProcedures.frameStatements] at ih ⊢
      rw [ih, Bool.and_assoc]

private def ScalarArms (validityAllowed : Bool) (arms : List Statement.ArmCode) : Prop :=
  ∀ arm ∈ arms, ScalarFunctions.frameCondition [] arm.1 validityAllowed = true ∧
    ScalarProcedures.frameStatements [] arm.2 validityAllowed = true

private theorem lower_arms_scalar {validityAllowed : Bool} {arms : List Statement.ArmCode} {otherwise : List Predicate.Statement}
    (checked : ScalarArms validityAllowed arms) (alternative : ScalarProcedures.frameStatements [] otherwise validityAllowed = true) :
    ScalarProcedures.frameStatements [] (Statement.lowerArms arms otherwise) validityAllowed = true := by
  induction arms with
  | nil => exact alternative
  | cons arm rest ih =>
      have first := checked arm (List.mem_cons_self ..)
      have later := ih (fun seen member => checked seen (List.mem_cons_of_mem _ member))
      simp only [Statement.lowerArms, ScalarProcedures.frameStatements, ScalarProcedures.frameStatement,
        first.1, first.2,
        later, Bool.and_self]

/-- Scalar-body membership follows from the original source tree and closed
routine frame, including every conditional arm and loop body. -/
theorem tail_scalar {readers : Readers} {names source stop required seen result code}
    (original : TailCodeAt (sourceReaders readers) names source stop required seen result code)
    (closed : ClosedFunctionContext source.context)
    (functions : source.catalog = {}) (procedures : source.procedures = {}) :
    ScalarProcedures.frameStatements [] code source.context.procedureEffects = true := by
  apply TailCodeAt.rec
    (motive_1 := fun source _ code _ => ClosedFunctionContext source.context →
      source.catalog = {} → source.procedures = {} → ScalarProcedures.frameStatements [] code source.context.procedureEffects = true)
    (motive_2 := fun source _ _ arms _ => ClosedFunctionContext source.context →
      source.catalog = {} → source.procedures = {} → ScalarArms source.context.procedureEffects arms)
    (motive_3 := fun source _ code _ => ClosedFunctionContext source.context →
      source.catalog = {} → source.procedures = {} → ScalarProcedures.frameStatements [] code source.context.procedureEffects = true)
    (motive_4 := fun source _ _ _ _ code _ => ClosedFunctionContext source.context →
      source.catalog = {} → source.procedures = {} → ScalarProcedures.frameStatements [] code source.context.procedureEffects = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ original closed functions procedures
  · intro source result item _ _ _ _ _ reading closed functions procedures
    simp only [ScalarProcedures.frameStatements,
      Bool.and_true]
    exact basic_scalar reading closed functions procedures
  · intro source state result codes alternative _ _ arms otherwise closing armsIH elseIH closed functions procedures
    exact lower_arms_scalar (armsIH closed functions procedures) (elseIH closed functions procedures)
  · intro source iteration result lower upper body _ _ _ header kind bounds inside insideIH closed functions procedures
    have localClosed : ClosedFunctionContext (loopChild (sourceReaders readers).statement source iteration).context :=
      ⟨closed.pure, closed.noArguments, closed.noNames, closed.arrayViews⟩
    have bodyScalar := insideIH localClosed functions procedures
    have endpoints := bounds.source_frame closed
    change ScalarProcedures.frameStatements [] body source.context.procedureEffects = true at bodyScalar
    simp only [ScalarProcedures.frameStatements,
      ScalarProcedures.frameStatement, endpoints.1, endpoints.2, bodyScalar, Bool.and_self]
  · intro source iteration result body _ _ _ header kind _ _ closed _ _
    have impure := (Statement.arrayHeader_accepted (Statement.forHeader_array kind header.header)).1
    rw [closed.pure] at impure
    contradiction
  · intro source before read after condition body _ guard _ _ insideIH closed functions procedures
    intro arm member
    have same := List.mem_singleton.mp member
    subst arm
    exact ⟨condition_source_scalar closed guard, insideIH closed functions procedures⟩
  · intro source before read after final condition body rest _ guard _ _ _ insideIH restIH closed functions procedures
    intro arm member
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨condition_source_scalar closed guard, insideIH closed functions procedures⟩
    · exact restIH closed functions procedures arm later
  · intro source state _ closed functions procedures
    simp only [ScalarProcedures.frameStatements]
  · intro source state body _ _ insideIH closed functions procedures
    exact insideIH closed functions procedures
  · intro source stop required seen _ _ _ closed functions procedures
    simp only [ScalarProcedures.frameStatements]
  · intro source stop required seen first result head rest _ _ _ _ _ _ headIH restIH closed functions procedures
    rw [scalars_append]
    exact Bool.and_eq_true_iff.mpr ⟨headIH closed functions procedures, restIH closed functions procedures⟩

private theorem initializer_scalar {item : LocalInitializer} {before after : SharedRanges}
    (checked : item.check before = some after) : ScalarFunctions.scalarActual item.value = true := by
  unfold LocalInitializer.check at checked
  split at checked
  · assumption
  · contradiction

private theorem initializers_scalar {items : List LocalInitializer} {before after : SharedRanges}
    (checked : checkInitializers before items = some after) :
    items.all (fun item => ScalarFunctions.scalarActual item.value) = true := by
  induction items generalizing before with
  | nil => rfl
  | cons item rest ih =>
      simp only [checkInitializers, Option.bind_eq_some_iff] at checked
      obtain ⟨middle, first, later⟩ := checked
      rw [List.all_cons]
      exact Bool.and_eq_true_iff.mpr ⟨initializer_scalar first, ih later⟩

private theorem phases_scalar {phases : InitializerPhases} {before : SharedRanges} {after : InitializedRanges}
    (checked : phases.check before = some after) :
    phases.items.all (fun item => ScalarFunctions.scalarActual item.value) = true := by
  obtain ⟨middle, first, later, _⟩ := phases.check_success checked
  rw [InitializerPhases.items, List.all_append, initializers_scalar first, initializers_scalar later]
  rfl

private theorem procedure_results_scalar {context formals actuals}
    (source : ProcedureResultsAt context formals actuals) (validityAllowed : Bool) :
    actuals.all (fun v => ScalarFunctions.frameActual [] v validityAllowed) = true := by
  induction source with
  | nil => rfl
  | input _ _ ih => exact ih
  | output _ head _ ih =>
      rw [List.all_cons]
      refine Bool.and_eq_true_iff.mpr ⟨?_, ih⟩
      cases head <;> rfl

/-- Original result syntax alone determines the scalar result fragment. -/
theorem result_scalar {text context info item scan actuals}
    (source : ResultValuesAt text context info item scan actuals)
    (closed : ClosedFunctionContext context) :
    actuals.all (fun v => ScalarFunctions.frameActual [] v
      (context.procedureEffects && decide (item.kind = .function))) = true := by
  cases source with
  | function kind reading =>
      rw [List.all_cons]
      simp only [List.all_nil, kind, decide_true, Bool.and_true]
      exact actual_source_scalar closed reading
  | procedure _ reading => exact procedure_results_scalar reading _

/-- The existing source-derived phased checker, original body tree and result
syntax imply successful inference at the original native callable prefix. The
conservative-footer inclusion is a separate source-history theorem. -/
theorem routine_inference {reader calls text globals info result readers}
    {frames : CompletionFrames (declarationReaders reader calls)
      text globals info result}
    (source : RoutineCode frames readers) (specRows : List ApplicationPackageInitializers.SpecificationItem)
    (tables : ApplicationPackageRoutineClosedFrames.Tables globals)
    {schema : StateSchema} {earlier : EffectEnvironment} {initialized : InitializedRanges} {after : Flow}
    (checked : (source.definition specRows).checkPhased schema earlier source.context
      (source.phases specRows) = some (initialized, after)) :
    ∃ effects, (source.definition specRows).inferEffects earlier = some effects := by
  have phases := RoutineDefinition.checkPhased_success checked
  have initial := phases_scalar phases.1
  have scalar := tail_scalar source.bodySource (frames.closed_context tables) rfl rfl
  have results := result_scalar source.resultSource (frames.closed_context tables)
  rw [← source.procedureEffects specRows] at scalar
  obtain ⟨effects, inferred⟩ := body_inference scalar phases.2.1
  change inferBodyEffects earlier (source.definition specRows).layout
    (source.definition specRows).body (source.definition specRows).signature.procedureSignature.isSome = some effects at inferred
  have initialEq : (source.definition specRows).initializers.all
      (fun item => ScalarFunctions.scalarActual item.value) = true := initial
  let item := frames.signature.info.routineAt (info.completed + 1)
  have disabled : (frames.bodySource.context.procedureEffects && decide (item.kind = .function)) = false := by
    change (decide (item.kind = .procedure) && decide (item.kind = .function)) = false
    cases kind : item.kind <;> decide
  have resultsEq : (source.definition specRows).results.all ScalarFunctions.scalarActual = true := by
    change (source.results.all fun value => ScalarFunctions.frameActual [] value
      (frames.bodySource.context.procedureEffects && decide (item.kind = .function))) = true at results
    rw [disabled] at results
    exact results
  refine ⟨(source.definition specRows).initialEffects.merge
    (effects.merge (source.definition specRows).resultEffects), ?_⟩
  simp only [RoutineDefinition.inferEffects, initialEq, resultsEq, Bool.and_self, ite_true,
    inferred, Option.map_some]

end Silver.ApplicationPackageRoutineEffects
