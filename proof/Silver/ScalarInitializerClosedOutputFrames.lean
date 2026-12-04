module

public import Silver.ScalarInitializerClosedOutputs

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions

private theorem outputFrameStep {file readFrame frame formal count catalog bodies lengths input next}
    (source : OutputPrefix.StepAt file readFrame frame formal count catalog bodies lengths input next)
    (prior : StatementFrame file frame count) (typed : ProcedureBindings.ValidFormal file.prefixBytes formal) :
    StatementFrame file next count := by
  let shifted := {frame with position := fixedAfter file.prefixBytes input.after ";" false}
  have valid : Expressions.ValidState file.prefixBytes shifted := Expressions.model_state_position_valid file.prefixBytes frame prior.valid _
    (fixedAfter_result_bound _ _ ";" false (by decide))
  have installed : next = appendProcedureParameter shifted formal := source.installed
  have nonzero : (appendProcedureParameter shifted formal).position ≠ 0 := installed ▸ source.accepted
  have grows := (appendProcedureParameter_grows shifted formal nonzero).1
  have keptNames := congrArg ParserState.names source.fields
  have keptArgument := congrArg ParserState.dynamicFirst source.fields
  refine ⟨installed ▸ appendProcedureParameter_valid valid typed,
    installed ▸ appendProcedureParameter_headerReady prior.scalars typed.2.2.1,
    installed ▸ Nat.le_trans prior.countBound grows, keptNames.trans prior.names, keptArgument.trans prior.noArgument, ?_⟩
  rw [source.position]
  exact Nat.le_trans prior.first (Nat.le_of_lt source.advances)

private theorem outputFrameRows {file readFrame frame count catalog bodies lengths formals rows final}
    (source : OutputPrefix.SourceAt file readFrame count catalog bodies lengths formals frame rows final)
    (prior : StatementFrame file frame count) (typed : ∀ f ∈ formals, ProcedureBindings.ValidFormal file.prefixBytes f) :
    StatementFrame file final count := by
  induction source with
  | done => exact prior
  | skip _ _ _ ih => exact ih prior (fun _ member => typed _ (List.mem_cons_of_mem _ member))
  | output _ _ step _ ih =>
    exact ih (outputFrameStep step prior (typed _ (List.mem_cons_self ..))) (fun _ member => typed _ (List.mem_cons_of_mem _ member))

theorem outputFrame {file frame count catalog bodies lengths rows final}
    (source : OutputPrefix.SourceAt file frame count catalog bodies lengths (OutputPrefix.formalWindow frame) frame rows final)
    (prior : StatementFrame file frame count) : StatementFrame file final count := by
  have first := procedureFormalStart_positive frame
  apply outputFrameRows source prior
  intro formal member
  obtain ⟨i, slot, rfl⟩ := List.mem_map.mp member
  obtain ⟨offset, bound, identity⟩ := List.mem_range'.mp slot
  simp only [Nat.one_mul] at identity
  exact prior.valid.procedures.2.2.1 _ (ProcedureBindings.parameter_mem (by omega) (by omega))

end Silver.ScalarFunctions.Initializers.ClosedPhysical
