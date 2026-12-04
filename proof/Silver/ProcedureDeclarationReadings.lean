module

public import Silver.ProcedureDeclarationModel
public import Silver.ProcedurePrefixReadings
public import Silver.FunctionDeclarationReadings
public import Silver.FunctionDeclarationMeaning

@[expose] public section

namespace Silver.Compose
open Predicate

/-- Exact initialized locals and source-written out assignments retained before
the ordinary body. Both binding passes use the same current formal suffix. -/
structure ProcedureInitializationSource (text : Source) (frame : ParserState) (arguments : Bool)
    (integers : List Integer.Declaration) (booleans : List BooleanDeclaration)
    (checks : List Integer.Obligation) (booleanChecks : List Predicate.Obligation)
    (actuals : List ScalarFunctions.Actual) : Prop where
  locals : FunctionLocalsAt text arguments frame integers booleans checks booleanChecks
    (functionLocals text frame arguments)
  inputs : ProcedureInputFramesAt (functionLocals text frame arguments)
    (procedureFormalStart (functionLocals text frame arguments))
    (procedureSourceBound text frame arguments)
  prefixRead : ProcedurePrefixAt text (procedureSourceStart text frame arguments)
    (functionLocals text frame arguments).scalarNames.length (procedureSourceStart text frame arguments)
    (procedureFormalStart (procedureSourceStart text frame arguments)) actuals (procedureSourceReady text frame arguments)

theorem procedureBodyAt_initialization {text outer frame first after arguments}
    (textValid : Expressions.ValidText text) (valid : Expressions.ValidState text frame)
    (accepted : (procedureBodyAt text outer frame first after arguments).position ≠ 0) :
    ∃ integers booleans checks booleanChecks actuals,
      ProcedureInitializationSource text frame arguments integers booleans checks booleanChecks actuals := by
  have stages := procedureBodyAt_stages accepted
  obtain ⟨integers, booleans, checks, booleanChecks, locals⟩ := functionLocals_reading textValid valid stages.locals
  let localFrame := functionLocals text frame arguments
  let start := procedureSourceStart text frame arguments
  have first := locals.preserves.firstProcedureParameter
  by_cases bare : procedureFormalCount frame = 0
  · have zero := (procedureFormalCount_zero frame).mp bare
    have bound : procedureSourceBound text frame arguments = localFrame := if_pos bare
    have ready : procedureSourceReady text frame arguments = start := if_pos bare
    have startZero : start.firstProcedureParameter = 0 := by
      change (procedureSourceBound text frame arguments).firstProcedureParameter = 0
      rw [bound]; exact first.trans zero
    refine ⟨integers, booleans, checks, booleanChecks, [], locals, ?_, ?_⟩
    · rw [bound]
      exact .bare stages.locals (first.trans zero)
    · rw [ready]
      apply ProcedurePrefixAt.done
      · exact ready ▸ stages.prefixReady
      · simp [procedureFormalStart, startZero]
  · have nonzero : frame.firstProcedureParameter ≠ 0 := fun zero => bare ((procedureFormalCount_zero frame).mpr zero)
    have localNonzero : localFrame.firstProcedureParameter ≠ 0 := fun zero => nonzero (first.symm.trans zero)
    have bound : procedureSourceBound text frame arguments = procedureInputFrame text localFrame := if_neg bare
    have acceptedInputs : (procedureInputFrame text localFrame).position ≠ 0 := bound ▸ stages.inputs
    have inputs : ProcedureInputFramesAt localFrame localFrame.firstProcedureParameter (procedureInputFrame text localFrame) :=
      procedureInputFrames_reading acceptedInputs
    have boundValid := inputs.valid (locals.valid valid) (Nat.pos_of_ne_zero localNonzero)
    have startFirst : start.firstProcedureParameter = localFrame.firstProcedureParameter := by
      change (procedureSourceBound text frame arguments).firstProcedureParameter = _
      rw [bound, inputs.fields]
    have startNonzero : start.firstProcedureParameter ≠ 0 := fun zero => localNonzero (startFirst.symm.trans zero)
    have ready : procedureSourceReady text frame arguments = procedurePrefix text start localFrame.scalarNames.length := if_neg bare
    have names : Expressions.ValidNames text start.names := by
      change Expressions.ValidNames text (procedureSourceBound text frame arguments).names
      rw [bound]; exact boundValid.2.1
    obtain ⟨actuals, prefixRead⟩ := procedurePrefix_reading (readFrame := start) (frame := start)
      (index := start.firstProcedureParameter) (declarationCount := localFrame.scalarNames.length)
      textValid names (ready ▸ stages.prefixReady)
    refine ⟨integers, booleans, checks, booleanChecks, actuals, locals, ?_, ?_⟩
    · simpa only [bound, procedureFormalStart, if_neg localNonzero] using inputs
    · simpa only [ready, procedureFormalStart, if_neg startNonzero] using prefixRead

structure ProcedureHeaderStages (text : Source) (state : ParserState) (arguments : Bool) : Prop where
  allowed : ¬procedureHeaderRejected text state arguments
  parameters : (procedureHeaderParameters text state arguments).position ≠ 0
  bodyStart : (procedureHeaderFrame text state arguments).position ≠ 0
  body : (procedureBodyAt text state (procedureHeaderFrame text state arguments)
    (procedureNameFirst text state) (procedureNameAfter text state) arguments).position ≠ 0
  equation : procedureDeclarationAt text state arguments =
    procedureBodyAt text state (procedureHeaderFrame text state arguments)
      (procedureNameFirst text state) (procedureNameAfter text state) arguments

theorem procedureDeclarationAt_stages {text state arguments}
    (accepted : (procedureDeclarationAt text state arguments).position ≠ 0) :
    ProcedureHeaderStages text state arguments := by
  dsimp only [procedureDeclarationAt] at accepted
  split at accepted
  · exact False.elim (accepted rfl)
  · rename_i allowed
    split at accepted
    · exact False.elim (accepted rfl)
    · rename_i parameters
      split at accepted
      · exact False.elim (accepted rfl)
      · rename_i ready
        refine ⟨allowed, parameters, ready, accepted, ?_⟩
        dsimp only [procedureDeclarationAt]
        rw [ite_eq_right allowed, ite_eq_right parameters, ite_eq_right ready]

end Silver.Compose
