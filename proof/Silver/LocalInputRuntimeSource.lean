module

public import Silver.InputSpecCertificate
public import Silver.InputBodyCertificate
public import Silver.InputLibcCertificate
public import Silver.OutputSourceBridge
public import Silver.LocalInputRuntimeRender
public import Silver.LocalInputRuntimeTransition
public import Silver.LocalInputRuntimeTrace
import all Init.Data.Repr

@[expose] public section

/-! Correspondence for the entire input child package and its POSIX
binding. The checked output runtime includes the imported status setter.
The Ada frontend, Static erasure, native audit and the external calls
remain subject to their separate tool and platform premises. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

namespace Silver.LocalInput.Runtime

theorem actual_specification : Source.inputSpecTokens = specification := by decide +kernel
theorem actual_body : Source.inputBodyTokens = program.render := by decide +kernel
theorem actual_binding : Source.inputLibcTokens = binding := by decide +kernel

/-- Static invariants include a conditional expression over the declared
arrays. The fixed observations cannot read the descriptor, set status,
or transfer control. -/
theorem ghost_blocks_no_effect_calls (action : Ghost) :
    ∀ token ∈ action.render,
      token ≠ "silver_input_libc" ∧ token ≠ "silver_output_libc" ∧
      token ≠ "read_byte" ∧ token ≠ "set_exit_status" ∧ token ≠ "return" ∧ token ≠ "exit" := by
  cases action with
  | stop kind => cases kind <;> decide +kernel
  | reset | recordByte | invariants => decide +kernel

structure CheckedSource : Prop where
  spec : Source.lex Source.inputSpec = some Source.inputSpecTokens
  body : Source.lex Source.inputBody = some Source.inputBodyTokens
  libc : Source.lex Source.inputLibcSpec = some Source.inputLibcTokens
  specShape : Source.inputSpecTokens = specification
  translation : Source.inputBodyTokens = program.render
  libcShape : Source.inputLibcTokens = binding
  bounds : width = 64 ∧ attempts = width + 48
  read : program.call.descriptor = 0 ∧ program.call.count = 1
  output : Output.SourceBridge.CheckedSource

theorem checked_source : CheckedSource where
  spec := Source.inputSpecTokens_correct
  body := Source.inputBodyTokens_correct
  libc := Source.inputLibcTokens_correct
  specShape := actual_specification
  translation := actual_body
  libcShape := actual_binding
  bounds := ⟨rfl, rfl⟩
  read := ⟨rfl, rfl⟩
  output := Output.SourceBridge.checked_source

theorem authoritative_runtime_correct (os : External) (r : Reader) :
    CheckedSource ∧ Refines (replies os) r (program.execute os r) :=
  ⟨checked_source, program_refines os r⟩

theorem source_execution {p : Program} (valid : p.Valid) (os : External)
    (output : Sequence.OutputEnvironments) :
    let env : Environment := ⟨replies os, output⟩
    CheckedSource ∧ Assurance p env ∧
      Returned os output {} (p.run env).events (p.run env).cursor (p.observe env) := by
  let env : Environment := ⟨replies os, output⟩
  have execution := Program.assured valid env
  exact ⟨checked_source, execution, returned_iff.mpr ⟨execution.trace, rfl⟩⟩

/-- Every modeled input stream admits an external realization. The
observable results use the exit setter and output effects in source order. -/
theorem authoritative_execution {p : Program} (valid : p.Valid) (env : Environment) :
    CheckedSource ∧ Assurance p env ∧
      ∃ os, replies os = env.input ∧
        Returned os env.output {} (p.run env).events (p.run env).cursor (p.observe env) := by
  obtain ⟨input, output⟩ := env
  obtain ⟨os, rfl⟩ := realizes input
  have run := source_execution valid os output
  exact ⟨run.1, run.2.1, os, rfl, run.2.2⟩

end Silver.LocalInput.Runtime
