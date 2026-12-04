module

public import Silver.ScalarInitializerApplicationReading

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Packages Occurrence ExpressionFunctions ExpressionFunctions.PackageNative
open ApplicationPackageRoutineSources ApplicationPackageDeclarations

/-- The accepted package history supplies native metadata types before and after
all completions, including the library passed to the expression and ordinary
readers after the native signature write. -/
theorem Program.packedCataloguesTyped {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) :
    p.packageResult.info.Typed ∧ ∀ row ∈ p.history.rows,
      row.before.info.Typed ∧ (ExpressionFunctions.packageHeader (sources.prefix .packageBody)
        row.before.globals row.before.info).catalog.library.Typed ∧ row.result.info.Typed := by
  have frames := p.history.physical_frames p.valid p.specified p.specAccepted p.bodyGuard p.complete
  refine ⟨frames.1, ?_⟩
  intro row member
  obtain ⟨before, after, _⟩ := frames.2 row member
  exact ⟨before.typed, readSignature_completion_typed (specification_prefix_valid sources p.valid .packageBody)
    row.before.globals before.framed row.before.info before.typed, after.typed⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
