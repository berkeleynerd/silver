module

public import Silver.ProtectedEnvironmentSafety
public import Silver.ProtectedToolNative

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools

variable {ctx : Context} {sources : ApplicationUnits.Bundle}

theorem Reading.scan_closure (reading : Reading ctx sources) :
    Protected.Receipt.ScanClosure reading.metadata reading.acquisitionEdge := by
  intro caller id site target
  have marked := reading.acquisition_closure caller id site target
  cases caller <;> exact marked

/-- Source and protected tool guarantees for the same artifact. The
workspace and the native file consumers are separate from this theorem. -/
theorem protected_execution {host : Protected.Driver.Host} {Artifact : Type}
    {tools : Protected.Tools Artifact}
    (contract : Protected.Contract ctx host tools) (reading : Reading ctx sources) :
    Nonempty reading.EnvironmentSafety ∧
      ∃ artifact steps, Protected.Execution host tools reading artifact steps ∧
        CheckedExecution (tools.project (Protected.Driver.job host reading)) reading artifact steps := by
  obtain ⟨artifact, steps, compiled⟩ := Protected.automatic_pipeline contract reading
  exact ⟨reading.environment_safety, artifact, steps, compiled, compiled.projected⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
