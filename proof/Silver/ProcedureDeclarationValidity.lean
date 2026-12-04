module

public import Silver.ProcedureHeaderValidity
public import Silver.ProcedureDeclarationPreservation
public import Silver.ComposeContracts

@[expose] public section

namespace Silver.Compose
open Silver.Compose.Expressions Named

private theorem procedure_invalid_valid (text : Source) : ValidState text invalidState := by
  simp [ValidState, Names.ValidContext, Names.ValidNameState, ValidCursor, ValidNames, NameState.Valid, invalidState,
    ScalarExpression.ValidEnvironment, ScalarExpression.maxBindings,
    ArrayBindings.ValidNativeEnvironment, ArrayBindings.ValidTable, ArrayBindings.ValidTypes,
    ArrayBindings.Env.table, ArrayBindings.ValidInitials, ArrayBindings.maxTypes, ArrayBindings.maxBindings,
    IntegerSubtypes.ValidEnvironment, IntegerSubtypes.maxBindings,
    BooleanBindings.ValidEnvironment, BooleanBindings.maxBindings,
    FunctionBindings.ValidMetadata, FunctionBindings.maxFunctions, FunctionBindings.maxFormals,
    ProcedureBindings.ValidMetadata, ProcedureBindings.maxProcedures, ProcedureBindings.maxFormals]

theorem procedureBodyAt_valid (text : Source) (outer frame : ParserState)
    (first after : Nat) (arguments : Bool)
    (outerValid : ValidState text outer)
    (metadata : ProcedureBindings.ValidMetadata text frame.procedures)
    (firstBound : frame.firstProcedureParameter ≤ frame.procedures.parameters.length)
    (space : frame.procedures.items.length < ProcedureBindings.maxProcedures)
    (span : ProcedureBindings.NameSpan text first after)
    (growth : outer.procedures.parameters.length ≤ frame.procedures.parameters.length) :
    ValidState text (procedureBodyAt text outer frame first after arguments) := by
  have signatureValid : ProcedureBindings.ValidSignature text frame.procedures
      (procedureSourceEntry frame first after) := by
    refine ⟨span, ?_⟩
    by_cases bare : frame.firstProcedureParameter = 0
    · simp [procedureSourceEntry, procedureFormalCount, bare]
    · simp only [procedureSourceEntry, procedureFormalCount, ite_eq_right bare, Nat.add_one_ne_zero, ↓reduceIte]
      exact ⟨Nat.pos_of_ne_zero bare, firstBound, Nat.le_refl _⟩
  have extended := ProcedureBindings.append_valid metadata space signatureValid
  rcases outerValid with ⟨position, names, dynamic, target, capacity, scalars, arrays,
    subtypes, booleans, functions, parameterBound, parameterCapacity,
    oldMetadata, procedureBound, procedureCapacity⟩
  rw [procedureBodyAt_equation]
  split
  · exact procedure_invalid_valid text
  · split
    · exact procedure_invalid_valid text
    · split
      · exact procedure_invalid_valid text
      · split
        · exact procedure_invalid_valid text
        · exact ⟨fixedAfter_result_bound text _ ";" false (by decide), names, dynamic, target, capacity,
            scalars, arrays, subtypes, booleans, functions, parameterBound, parameterCapacity,
            extended, by
              change outer.firstProcedureParameter ≤ frame.procedures.parameters.length + 1
              omega, procedureCapacity⟩

/-- Every model state is covered, including malformed headers and rejected
bodies. No body-safety assumption is needed to preserve scanner metadata. -/
theorem procedureDeclarationAt_valid (text : Source) (state : ParserState) (arguments : Bool)
    (stateValid : ValidState text state) : ValidState text (procedureDeclarationAt text state arguments) := by
  have subtypes := stateValid.2.2.2.2.2.2.2.1
  have metadata := stateValid.procedures
  dsimp only [procedureDeclarationAt]
  split
  · exact procedure_invalid_valid text
  · rename_i allowed
    split
    · exact procedure_invalid_valid text
    · rename_i parameters
      split
      · exact procedure_invalid_valid text
      · have pool := procedureHeader_pool metadata subtypes stateValid.arrayTypes parameters
        have facts := allowed
        simp only [procedureHeaderRejected, not_or, Bool.not_eq_true'] at facts
        have name := newNameAllowed_span text state _ _ arguments (Bool.eq_true_of_ne_false facts.2.2.1)
        obtain ⟨more, ext, _⟩ := pool.extension
        apply procedureBodyAt_valid text state (procedureHeaderFrame text state arguments)
          (procedureNameFirst text state) (procedureNameAfter text state) arguments stateValid pool.metadata pool.bound
        · change (procedureHeaderParameters text state arguments).procedures.items.length < _
          rw [pool.items]; have room := metadata.1; omega
        · exact ⟨name.1, name.2, function_nameAfter_bound text _⟩
        · change state.procedures.parameters.length ≤ (procedureHeaderParameters text state arguments).procedures.parameters.length
          rw [ext, List.length_append]; omega

end Silver.Compose
