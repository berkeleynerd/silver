module

public import Silver.ParameterSample
public meta import Silver.CertificateWitness

@[expose] public section
namespace Silver.Compose.ProcedureDeclarationNative.Relative
open Silver.PositionSamples

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

/-- A countermodel to extending the existing callee interface. Change
    only Skip_At, only outside its old text domain. -/
def shortCalls : Calls
  | .skip => fun text position => if text.length ≤ 4096 then skipAt text position else 0
  | fn => modelCalls fn

theorem old_lexical : HeaderLexical shortCalls where
  skip _ tv _ _ := ite_eq_left tv.2
  nameAfter _ _ _ _ := rfl
  take _ _ _ _ _ _ _ := rfl

theorem old_library :
    Library 4096 shortCalls ProcedureBindings.Native.modelCalls Named.Expressions.modelCalls where
  skip := old_lexical.skip
  nameAfter := old_lexical.nameAfter
  take := old_lexical.take
  formalType _ _ _ _ _ _ := rfl
  newName _ _ _ _ _ _ _ _ _ := rfl
  hide _ _ _ _ _ _ := rfl
  interpretation := ProcedureBindings.Native.Relative.model _ _
  append := rfl
  equal := rfl

/-- Even with the #716 metadata interpretation on all 4265 bytes, the
    very first import is underdetermined. This is a logical countermodel,
    not an alternative claim about the native implementation. -/
theorem missing_skip :
    HeaderLexical shortCalls ∧
    ProcedureBindings.Native.Relative.Interpreted 4265 ProcedureBindings.Native.modelCalls
      Named.Expressions.modelCalls ∧
    shortCalls .appendProcedureFormal = ProcedureBindings.Native.modelCalls.appendFormal ∧
    shortCalls .equal = ProcedureBindings.Native.modelCalls.equalName ∧
    shortCalls .skip later entry.position = 0 ∧ skipAt later entry.position = 4106 ∧
    ¬ StepImports shortCalls later entry false ∧
    procedureParameterStepBody.eval shortCalls
      ({text := later, state := entry, arguments := false} : Frame).locals = ⟨invalidState, false⟩ := by
  have size := later_sample.size
  have zero : shortCalls .skip later entry.position = 0 := by
    change (if later.length ≤ 4096 then skipAt later entry.position else 0) = 0
    rw [ite_eq_right (show ¬ later.length ≤ 4096 by omega)]
  have actual : skipAt later entry.position = 4106 := by kernel_exact (Eq.refl (4106 : Nat))
  refine ⟨old_lexical, ProcedureBindings.Native.Relative.model _ _, rfl, rfl, zero, actual, ?_, ?_⟩
  · intro assumptions
    have h := assumptions.skip
    rw [zero, actual] at h
    contradiction
  · rw [step_denotation]
    kernel_exact (Eq.refl (⟨invalidState, false⟩ : ProcedureParameterStepResult))

end Silver.Compose.ProcedureDeclarationNative.Relative
