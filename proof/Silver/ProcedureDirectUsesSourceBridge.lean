module

public import Silver.ProcedureDirectUsesSourceChecks
public import Silver.ProcedureDirectUsesMeaning

@[expose] public section

namespace Silver.Predicate.ProcedureDirectUsesNative

theorem actual_source_correspondence :
    SourceChecks.Checked Silver.Source.outputSpecTokens Silver.Source.outputBodyTokens ∧
    ∀ calls bindings, ProcedureBindings.SourceBridge.InterpretedSource bindings → LinkedSource calls bindings →
      ∀ text includeLocal, calls.executable text includeLocal = calls.model text includeLocal := by
  refine ⟨Silver.ProcedureDirectUsesSourceChecks.checked_source, ?_⟩
  intro calls bindings source linked text includeLocal
  rw [executable_interpreted calls bindings source linked, model_interpreted calls bindings source linked]


end Silver.Predicate.ProcedureDirectUsesNative
