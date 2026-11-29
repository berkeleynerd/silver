module

public import Silver.ApplicationPackageOriginalAssembly
public import Silver.ApplicationStringBoundsSafety

@[expose] public section

namespace Silver.ApplicationPackageBodies.SourceSyntax
open ApplicationPackages Compose Predicate Recursive

private theorem function_arguments_origin {text context input info frame slots values}
    (source : Basic.FunctionArgumentsAt text context input info frame slots values) :
    ∀ actual ∈ values, CallActualBoundsOrigin context.model.names actual := by
  induction source with
  | nil => simp
  | cons reading _ ih =>
    intro actual member
    rcases List.mem_cons.mp member with rfl | later
    · exact actual_boundsOrigin reading
    · exact ih _ later

private theorem procedure_arguments_origin {text context input info frame slots values}
    (source : Basic.ProcedureArgumentsAt text context input info frame slots values) :
    ∀ actual ∈ values, ProcedureActualBoundsOrigin context.model.names actual := by
  induction source with
  | nil => simp
  | value _ reading _ ih =>
    intro actual member
    rcases List.mem_cons.mp member with rfl | later
    · exact actual_boundsOrigin reading
    · exact ih _ later
  | target _ _ _ _ ih =>
    intro actual member
    rcases List.mem_cons.mp member with rfl | later
    · trivial
    · exact ih _ later

private theorem basic_bounds_origin {readers names source result item}
    (reading : BasicCodeAt readers names source result item) : item.BoundsOrigin source.context.names := by
  cases reading with
  | inherited _ _ original => exact basicStep_boundsOrigin original
  | functionCall context _ _ original =>
    obtain ⟨_, frame, entries, _, actuals⟩ := original
    simp only [Predicate.Statement.BoundsOrigin, CallBoundsOrigin]
    rw [← context]
    exact function_arguments_origin actuals
  | procedureCall context _ _ original =>
    obtain ⟨_, frame, entries, _, actuals⟩ := original
    simp only [Predicate.Statement.BoundsOrigin, ProcedureCallBoundsOrigin]
    rw [← context]
    exact procedure_arguments_origin actuals

private theorem origins_append {names : Compose.BindingEnvironment} {first rest : List Predicate.Statement}
    (head : StatementsBoundsOrigin names first) (tail : StatementsBoundsOrigin names rest) :
    StatementsBoundsOrigin names (first ++ rest) := by
  induction first with
  | nil => exact tail
  | cons item first ih =>
    simp only [StatementsBoundsOrigin] at head
    simp only [List.cons_append, StatementsBoundsOrigin]
    exact ⟨head.1, ih head.2⟩

/-- The original inherited and package-specific actuals, every arm and each
loop body retain their operand origins in the final Main String table. -/
theorem TailCodeAt.bounds_origin {readers names source stop required seen result code}
    (original : TailCodeAt readers names source stop required seen result code) :
    StatementsBoundsOrigin source.context.names code := by
  apply TailCodeAt.rec
    (motive_1 := fun source _ code _ => StatementsBoundsOrigin source.context.names code)
    (motive_2 := fun source _ _ arms _ => ∀ alternative, StatementsBoundsOrigin source.context.names alternative →
      StatementsBoundsOrigin source.context.names (Statement.lowerArms arms alternative))
    (motive_3 := fun source _ code _ => StatementsBoundsOrigin source.context.names code)
    (motive_4 := fun source _ _ _ _ code _ => StatementsBoundsOrigin source.context.names code)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ original
  · intro source result item _ _ _ _ _ reading
    simp only [StatementsBoundsOrigin]
    exact ⟨basic_bounds_origin reading, trivial⟩
  · intro source state result codes alternative _ _ _ _ _ armsIH elseIH
    exact armsIH _ elseIH
  · intro source iteration result lower upper body _ _ _ _ _ _ _ insideIH
    simp only [StatementsBoundsOrigin, Predicate.Statement.BoundsOrigin]
    exact ⟨insideIH, trivial⟩
  · intro source iteration result body _ _ _ _ _ _ insideIH
    simp only [StatementsBoundsOrigin, Predicate.Statement.BoundsOrigin]
    exact ⟨insideIH, trivial⟩
  · intro source before read after condition body _ guard _ _ insideIH alternative tail
    simp only [Statement.lowerArms, StatementsBoundsOrigin, Predicate.Statement.BoundsOrigin]
    exact ⟨⟨condition_boundsOrigin guard, insideIH, tail⟩, trivial⟩
  · intro source before read after final condition body rest _ guard _ _ _ insideIH restIH alternative tail
    simp only [Statement.lowerArms, StatementsBoundsOrigin, Predicate.Statement.BoundsOrigin]
    exact ⟨⟨condition_boundsOrigin guard, insideIH, restIH _ tail⟩, trivial⟩
  · intros
    simp only [StatementsBoundsOrigin]
  · intro source state body _ _ insideIH
    exact insideIH
  · intros
    simp only [StatementsBoundsOrigin]
  · intro source stop required seen first result head rest _ _ _ _ _ _ headIH restIH
    exact origins_append headIH restIH

end Silver.ApplicationPackageBodies.SourceSyntax

namespace Silver.ApplicationPackageOriginal
open Compose Compose.Expressions Predicate Packages ApplicationPackages
open ApplicationPackageDeclarations ApplicationPackageInitializers ApplicationPackageBodies.SourceSyntax
open ApplicationPackageMain ApplicationAdmission

set_option backward.dsimp.instances true

def MainSyntax.bodyObligations {reader completion calls sources result parsed library other readers packages}
    (source : @MainSyntax reader completion calls sources result parsed library other readers packages) :
    List Predicate.Obligation :=
  let original := library.input other sources parsed.specification.exports parsed.body.info
  let environment := source.inventory.environment packages
  statementsObligations original.context.names.shape original.context.analysis
    (original.context.flow original.input.scan.facts) source.code
    (ArrayBindings.booleanAnalysis original.context.arrayNames (BooleanBindings.analysis original.context.booleanNames))
    environment.functionSignatures environment.procedureSignatures

theorem MainSyntax.body_obligation_mem {reader completion calls sources result parsed library other readers packages}
    (source : @MainSyntax reader completion calls sources result parsed library other readers packages)
    {check : Predicate.Obligation} (member : check ∈ source.bodyObligations) : check ∈ source.predicateObligations :=
  List.mem_append_right _ (List.mem_append_right _ member)

/-- Every original argument witness determines its own runtime input. The
bounds of its declarations and the current package globals are those used
throughout this execution, including after a stateful call. -/
def SourceMeaning.BodyBounds {library reader packageReaders mainLibrary mainOther mainReaders other sources}
    (source : SourceMeaning library reader packageReaders mainLibrary mainOther mainReaders other sources)
    (inventory : List Predicate.Check) : Prop :=
  let entry := argumentFrame (mainLibrary.model mainOther) sources
    source.parsed.specification.exports source.parsed.body.info
  let final := declarationsFrame (mainLibrary.model mainOther) sources
    source.parsed.specification.exports source.parsed.body.info
  let hasArgument := (contextClauses (mainLibrary.model mainOther) sources source.parsed.body.info).argumentsWith
  let original := mainLibrary.input mainOther sources source.parsed.specification.exports source.parsed.body.info
  let environment := source.main.inventory.environment (buildSummaryLibrary source.package.entries).environment
  StatementsBoundsOrigin original.context.names source.main.code ∧
    Applications.StringPathBounds inventory original.context.names source.main.bodyObligations ∧
    ∀ fallback, MainArgumentAt (textOf sources) entry hasArgument fallback →
      ∀ (arguments : Arguments.Runtime.Arguments) (backing : BoundsStore),
        let input := runtimeInput hasArgument fallback arguments
        let valid := runtimeInputValid hasArgument arguments
        let initial := if hasArgument then argumentDeclaration.executeBounds backing input else backing
        let bounds := executeDeclarationsBounds input source.main.inventory.strings initial
        let values := source.main.inventory.runtimeValues hasArgument input
        Applications.StatementsActualBoundsSafe environment (Packages.initialState source.parsed.body.info.stateSchema)
          bounds original.context.names input valid values source.main.code
          (source.main.inventory.runtimeIntegers entry final)
          (source.main.inventory.runtimeBooleans entry values input valid)

theorem SourceMeaning.body_bounds {library reader packageReaders mainLibrary mainOther mainReaders other sources}
    (source : SourceMeaning library reader packageReaders mainLibrary mainOther mainReaders other sources)
    (native : source.NativeFacts) (checked : source.Checked)
    (environment : (source.main.inventory.environment (buildSummaryLibrary source.package.entries).environment).Valid
      source.parsed.body.info.stateSchema)
    (initial : source.parsed.body.info.stateSchema.Fits (Packages.initialState source.parsed.body.info.stateSchema))
    {inventory : List Predicate.Check}
    (included : ∀ check ∈ source.main.predicateObligations, Predicate.Check.path check ∈ inventory) :
    source.BodyBounds inventory := by
  let entry := argumentFrame (mainLibrary.model mainOther) sources source.parsed.specification.exports source.parsed.body.info
  let hasArgument := (contextClauses (mainLibrary.model mainOther) sources source.parsed.body.info).argumentsWith
  let original := mainLibrary.input mainOther sources source.parsed.specification.exports source.parsed.body.info
  let headers := fun {fallback : Source} (argument : MainArgumentAt (textOf sources) entry hasArgument fallback)
      (args : Arguments.Runtime.Arguments) (backing : BoundsStore) =>
    original_main_bounds (program := source.main.headerProgram fallback) (argument.runtime_start args)
      source.main.declarations rfl rfl rfl (textOf_valid native.valid) checked.entry backing
  obtain ⟨fallback, argument⟩ := source.original_argument native
  have count : original.context.names.length ≤ maxBindings :=
    (headers argument [] (fun _ => StringObjectBounds.Bounds.canonical 0)).2.1
  have paths : Applications.StringPathBounds inventory original.context.names source.main.bodyObligations :=
    Applications.StringPathBounds.of_checks count
      (fun check member => included check (source.main.body_obligation_mem member))
      (fun check member => List.all_eq_true.mp checked.mainObligations check (source.main.body_obligation_mem member))
  have origin := source.main.body.bounds_origin
  refine ⟨origin, paths, ?_⟩
  intro fallback argument arguments backing
  obtain ⟨metadata, _, _, _, _, compatible, _⟩ := headers argument arguments backing
  have executed := source.parsed.specified ▸
    readSpecification_exec reader (sources.prefix .packageSpecification) {units := sources.units}
  have seed := RuntimeArraySeed.argument_frame (mainLibrary.bodyCalls mainOther) sources
    source.parsed.specification.exports source.parsed.body.info (RuntimeArraySeed.specification_seed executed)
  have states := source.main.inventory.runtime_stores (argument.runtime_start arguments) source.main.declarations
    (textOf_valid native.valid) checked.entry seed
  have scalars := scalar_declarations_count_bound source.main.declarations.integers
    checked.entry.native.base.2.2.2.2.2.1.1
  have allowed := states.2.2.1
  rw [← mainLibrary.runtime_initial_flow mainOther sources source.parsed.specification.exports
    source.parsed.body.info scalars] at allowed
  exact Applications.statements_actual_bounds environment initial compatible metadata origin checked.body.form
    checked.body.check states.1 states.2.1 allowed states.2.2.2.1 paths

end Silver.ApplicationPackageOriginal
