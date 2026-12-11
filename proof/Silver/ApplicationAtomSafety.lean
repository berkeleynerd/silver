module

public import Silver.ApplicationExecution

@[expose] public section

/-! Ordinary leaf safety is reused with the complete Main expression state.
The extra package-state invariant follows from the checked library at the
exact resolved procedure identity and already-checked input tuple. -/
namespace Silver.Applications
open Bindings Compose Predicate
open ScalarFunctions (Frame)

structure ExecutionSound (schema : Packages.StateSchema) (shape : Shape) (analysis : Integer.Analysis)
    (flow : Flow) (input : Source) (valid beforeRejected : Bool)
    (result : Execution) (ordinary : Option Execution) : Prop where
  state : Fits shape input result.values
  effects : Sequence.EffectsValid result.effects
  invalid_no_output : valid = false → NoOutput result.effects
  next : flow.path.Allows valid input.length (rejectedAfter beforeRejected result.effects)
  agreement : ordinary = some result
  scalars : Integer.Fits flow.scalars result.integers
  declared : Integer.Fits analysis.declared result.integers
  globals : schema.Fits result.globals

theorem atomGlobals_fits {schema : Packages.StateSchema} {environment : Environment} {globals : Frame}
    {shape : Shape} {analysis : Integer.Analysis} {before after : Flow} {hasArguments : Bool}
    {booleanAnalysis : Boolean.Analysis} {integers : Integer.Store} {booleans : Boolean.Store}
    {item : Predicate.Statement} {input : Source} {values : Values} {valid rejected : Bool}
    (certified : environment.Valid schema) (globalsFit : schema.Fits globals)
    (wellFormed : item.WellFormed hasArguments shape booleanAnalysis)
    (checked : item.check (signatures := environment.functionSignatures)
      (procedures := environment.procedureSignatures) shape analysis before booleanAnalysis = some after)
    (state : Fits shape input values) (allowed : before.Allows valid input.length rejected integers) :
    schema.Fits (atomGlobals environment globals ⟨values, input, valid, integers, booleans⟩ item) := by
  cases item <;> try exact globalsFit
  case procedureCall call =>
    simp only [Predicate.Statement.WellFormed] at wellFormed
    simp only [Predicate.Statement.check] at checked
    split at checked
    · rename_i accepted
      obtain ⟨resolved, found, _, inputs, _⟩ := call.check_success accepted
      have bound := call.resolve_success found
      have readable := ScalarProcedures.bindActuals_inputs_readable wellFormed bound.2
      have actuals := ScalarFunctions.checkActuals_sound (state := ⟨values, input, valid, integers, booleans⟩)
        state readable allowed inputs
      simpa only [atomGlobals, procedureGlobals, executeProcedure, found, Execution.ofProcedure] using
        (environment.invokeProcedure_valid certified globalsFit bound.1 actuals.2).1
    · contradiction

private theorem checkedProcedure_agrees {schema : Packages.StateSchema} {environment : Environment} {globals : Frame}
    {shape : Shape} {analysis : Integer.Analysis} {before : Flow} {hasArguments rejected : Bool}
    {booleanAnalysis : Boolean.Analysis} {state : ScalarFunctions.State} {call : ScalarProcedures.Call}
    (certified : environment.Valid schema) (globalsFit : schema.Fits globals)
    (readable : call.Readable hasArguments shape booleanAnalysis)
    (checked : call.check environment.procedureSignatures shape analysis before booleanAnalysis = true)
    (strings : Fits shape state.input state.values) (allowed : before.Allows state.inputValid state.input.length rejected state.integers) :
    checkedProcedure environment globals state call = some (executeProcedure environment globals state call) := by
  obtain ⟨resolved, found, _, inputCheck, outputCheck⟩ := call.check_success checked
  have resolvedEq := call.resolve_success found
  have inputs := ScalarFunctions.checkActuals_sound strings
    (ScalarProcedures.bindActuals_inputs_readable readable resolvedEq.2) allowed inputCheck
  have outputs := (environment.invokeProcedure_valid (world := ⟨state.input, state.inputValid⟩)
    certified globalsFit resolvedEq.1 inputs.2).2
  simp only [checkedProcedure, executeProcedure, found, Option.bind_some,
    ScalarFunctions.checkedActuals_agrees strings inputs.1,
    (ScalarFunctions.checkArguments_iff _ _).mpr inputs.2,
    (ScalarFunctions.checkArguments_iff _ _).mpr outputs, ↓reduceIte,
    ScalarProcedures.checkedCopyBack_agrees outputCheck outputs, Option.map_some]

theorem atom_execution_sound {schema : Packages.StateSchema} {environment : Environment} {globals : Frame}
    {shape : Shape} {analysis : Integer.Analysis} {before after : Flow} {hasArguments : Bool}
    {booleanAnalysis : Boolean.Analysis} {integers : Integer.Store} {booleans : Boolean.Store}
    {item : Predicate.Statement} {input : Source} {values : Values} {valid rejected : Bool}
    (certified : environment.Valid schema) (globalsFit : schema.Fits globals)
    (wellFormed : item.WellFormed hasArguments shape booleanAnalysis)
    (checked : item.check (signatures := environment.functionSignatures)
      (procedures := environment.procedureSignatures) shape analysis before booleanAnalysis = some after)
    (state : Fits shape input values) (printable : Bindings.Printable input)
    (allowed : before.Allows valid input.length rejected integers)
    (declaredState : Integer.Fits analysis.declared integers) :
    ExecutionSound schema shape analysis after input valid rejected
      (executeAtom environment globals input valid values integers booleans item)
      (checkedAtom environment globals input valid values integers booleans item) := by
  have ordinary := Predicate.statement_execution_sound_with_procedures
    (booleans := booleans)
    (environment.functionsAt_valid certified globalsFit) (environment.proceduresAt_valid (world := ⟨input, valid⟩) certified globalsFit)
    wellFormed checked state printable allowed declaredState
  have agrees : checkedAtom environment globals input valid values integers booleans item =
      some (executeAtom environment globals input valid values integers booleans item) := by
    cases item <;> try exact congrArg (Option.map (Execution.lift globals)) ordinary.agreement
    case procedureCall call =>
      simp only [Predicate.Statement.WellFormed] at wellFormed
      simp only [Predicate.Statement.check] at checked
      split at checked
      · exact checkedProcedure_agrees (state := ⟨values, input, valid, integers, booleans⟩)
          certified globalsFit wellFormed (by assumption) state allowed
      · contradiction
  rw [executeAtom_eq] at agrees ⊢
  exact ⟨ordinary.state, ordinary.effects, ordinary.invalid_no_output, ordinary.next,
    agrees, ordinary.scalars, ordinary.declared, atomGlobals_fits certified globalsFit wellFormed checked state allowed⟩

end Silver.Applications
