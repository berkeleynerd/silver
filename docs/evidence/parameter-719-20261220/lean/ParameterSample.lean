module

public import Silver.ParameterContract
public import Silver.PositionSamples
public meta import Silver.CertificateWitness

@[expose] public section
namespace Silver.Compose.ProcedureDeclarationNative.Relative
open Silver.PositionSamples

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- Entry after the opening parenthesis. Supply the enclosing Small
    subtype, but no procedure signatures or procedure formals. -/
def entry : ParserState :=
  {position := 4106, firstProcedureParameter := 1,
   subtypeNames := {items := [{first := 4054, after := 4059, bounds := ⟨0, 9⟩}]}}

def expected : ProcedureParameterStepResult :=
  ⟨{entry with position := 4123, procedures := {parameters := [arg 4106]}}, true⟩

theorem later_text : ValidText 4265 later := by
  have size := later_sample.size
  exact ⟨by omega, Nat.le_of_eq size⟩

theorem later_state : Input 4265 later entry := by
  have size := later_sample.size
  have base := (invalid_native later).base
  have subtypeValid : IntegerSubtypes.ValidEnvironment later entry.subtypeNames := by
    simp only [IntegerSubtypes.ValidEnvironment, entry, List.length_singleton, List.mem_singleton,
      forall_eq, size]
    exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  have good : FunctionDeclarationNative.NativeValidState later entry := by
    refine ⟨⟨?_, base.2.1, base.2.2.1, Nat.zero_le _, Nat.le_refl _, base.2.2.2.2.2.1,
      base.2.2.2.2.2.2.1, subtypeValid, base.booleans, base.functions,
      Nat.zero_le _, Nat.zero_le _, base.procedures, Nat.le_refl _, by decide, base.unit⟩,
      (invalid_native later).ready, (invalid_native later).bounds⟩
    change 4106 ≤ later.length + 1
    omega
  exact ⟨FunctionDeclarationNative.Relative.native_state_record later later_text entry good, good⟩

theorem later_insertion : procedureParameterStep later entry false = expected := by
  kernel_exact (Eq.refl expected)

theorem later_body {calls metadata names} (library : Library 4265 calls metadata names) :
    procedureParameterStepBody.eval calls
        ({text := later, state := entry, arguments := false} : Frame).locals = expected :=
  (body_contract library later_text later_state false).meaning.trans later_insertion

theorem later_result :
    Input 4265 later expected.state ∧
    expected.state.procedures.parameters = [arg 4106] ∧
    expected.closed = true ∧ expected.state.position = 4123 ∧
    ¬ Expressions.ValidText later ∧ ¬ FunctionBindings.Native.ValidText later ∧
    ¬ StateRecord entry ∧ ¬ StateRecord expected.state := by
  have ok := (model_contract later_text later_state false).valid
  rw [later_insertion] at ok
  have bad : ¬ FunctionBindings.Native.ValidText later := caller_boundary.2.1
  exact ⟨ok, rfl, rfl, rfl, bad, bad,
    fun h => (by decide : ¬ 4106 ≤ 4097) h.position,
    fun h => (by decide : ¬ 4123 ≤ 4097) h.position⟩

end Silver.Compose.ProcedureDeclarationNative.Relative
