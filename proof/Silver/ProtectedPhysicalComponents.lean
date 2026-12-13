module

public import Silver.ProtectedComponentPhysicalReader
public import Silver.ProtectedDeclarationPhysical
public import Silver.ScalarWorkerPackageSpecification

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
open Compose Compose.Expressions Occurrence Occurrence.Mixed ConditionNative.Reached ApplicationPackageDeclarations
open ApplicationPackageSourceBridge ApplicationPackageSourceBridge.InterpretedSource
open Packages.ProtectedObjects Specification.DeclarationNative

/-- The same nonlocal operations and object storage as the ordinary
specification reader. The call supplies its own component selector. -/
def physicalObject (w : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (backing : PackageCompletion.ObjectStorage) : ObjectWorker :=
  fun text frame info member =>
    (PackageObjectNative.run (PackageGlobals.calls w reader backing (PackageGlobals.flag w backing))
      text frame info false PackageNoCalls.noFunctions member).object

/-- The package entry and each continuation establish the input domain of
Protected_Spec_At. Its physical execution realizes the precise procedure slot
in the enclosing package tree, even on a rejected specification prefix. -/
structure ComponentExecution (lib : PhysicalLibrary) (static : BooleanElaboration.Native.SourceImports.Current.Library)
    (sources : ApplicationUnits.Bundle) (storage : WrapperStorage) (backing : PackageCompletion.ObjectStorage) : Prop where
  entry : ∀ info state, specificationStart (modelSpecificationCalls static.condition)
    (sources.prefix .packageSpecification) info = .loop state → Domain (sources.prefix .packageSpecification) state
  step : ∀ before after, Domain (sources.prefix .packageSpecification) before →
    Specification.packageStep static.condition (sources.prefix .packageSpecification) before = .next after →
    Domain (sources.prefix .packageSpecification) after
  components : OnFrames (sources.prefix .packageSpecification) static.condition
    (physicalObject lib.toPhysicalWorkers static.condition backing)
  declaration :
    let reader := static.condition
    let text := sources.prefix .packageSpecification
    let worker := physicalObject lib.toPhysicalWorkers reader backing
    ∀ prior state, Domain text state → ∀ wanted,
      Specification.DeclarationNative.procedure.Exec (withObject reader worker)
        (Specification.DeclarationNative.procedures storage.procedures) storage.specificationBacking
        (Specification.DeclarationNative.arguments prior text state.exports state.info)
        (fun store => wanted = Specification.DeclarationNative.result store) ↔
        wanted = (Specification.Native.modelProcedures reader storage.procedures).protectedSpec
          text state.exports state.info

theorem component_execution (lib : PhysicalLibrary) (static : BooleanElaboration.Native.SourceImports.Current.Library)
    {sources : ApplicationUnits.Bundle} (valid : sources.Valid) (storage : WrapperStorage)
    (backing : PackageCompletion.ObjectStorage) : ComponentExecution lib static sources storage backing := by
  let file := OriginalFile.packed sources .packageSpecification
  have size : ValidText file.prefixBytes := specification_prefix_valid sources valid .packageSpecification
  have agree : OnFrames file.prefixBytes static.condition (physicalObject lib.toPhysicalWorkers static.condition backing) := by
    intro s frame scope info
    have start : file.first ≤ max 1 s.position := by
      change (sources.units .packageSpecification).first ≤ _
      rw [valid.2.1]
      exact Nat.le_max_left _ _
    exact congrArg PackageObjectNative.Result.object
      (PackageGlobals.selected_component lib static backing (file := file) valid size s frame scope start info)
  refine ⟨fun _ _ entered => domain_start entered, fun _ _ prior step => domain_next size prior step, agree, ?_⟩
  dsimp only
  intro prior state reached wanted
  exact physical_exec static.condition _ storage.procedures storage.specificationBacking prior
    file.prefixBytes size agree state.exports reached.1 reached.2 state.info wanted

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageSpecification
end
