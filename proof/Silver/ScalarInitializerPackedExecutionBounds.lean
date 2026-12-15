module

public import Silver.ScalarInitializerPackedImportModel
public import Silver.ProtectedCurrentPhysicalReads
public import Silver.ProtectedCurrentCalleeBounds
public import Silver.ProtectedCurrentUnitSource

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative.Reached
open Silver.ApplicationPackageOriginal.OriginalTools (Tools)

/-- Each independent reading fixes the package and Main inventories before
execution. Their workers and all operator bounds are derived from that same
reading and from the physical library retained by the public context. -/
structure CurrentTools.CheckedExecution {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
    {Artifact : Type} (tools : Tools Artifact) (reading : CurrentTools.Reading ctx sources)
    (artifact : Artifact) (steps : Nat) : Prop extends CurrentTools.Execution tools reading artifact steps where
  mainBounds : ∀ original : CurrentTools.Reading ctx sources, original.original.main.BodyBounds
  localCallees : ∀ original : CurrentTools.Reading ctx sources, original.original.main.declarations.ClosedCallees
  packageCallees : ∀ original : CurrentTools.Reading ctx sources, original.PackageCalleeBounds
  packageContext : ∀ original : CurrentTools.Reading ctx sources, original.OriginalUnitIOLoaded
  physicalReads : ∀ original : CurrentTools.Reading ctx sources, original.PhysicalReads

theorem SourceLibraries.execution (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) {sources : ApplicationUnits.Bundle}
    (represented : sources.Representable) {Artifact : Type} {tools : Tools Artifact}
    (contract : CurrentTools.ToolContract (lib.context ambient storage) tools) :
    let ctx := lib.context ambient storage
    let actual := CurrentOuter.callees lib.outer lib.units storage (ctx.callbacks sources represented)
    (ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)).accepted = true →
      ∃ reading : CurrentTools.Reading ctx sources, ∃ artifact steps,
        CurrentTools.CheckedExecution tools reading artifact steps := by
  dsimp only
  intro accepted
  have admitted := lib.readers.admitted lib.outer lib.base lib.units lib.unitSource storage ambient sources represented accepted
  obtain ⟨reading, artifact, steps, execution⟩ := CurrentTools.admitted_execution contract admitted
  exact ⟨reading, artifact, steps, execution, fun original => original.mainBounds,
    fun original => original.original.main.declarations.closedCallees, fun original => original.packageCalleeBounds,
    fun original => original.original_unit_ioLoaded, fun original => original.physicalReads⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
