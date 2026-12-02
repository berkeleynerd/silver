module

public import Silver.ScalarInitializerPackedImportModel
public import Silver.ScalarExecutableMainBounds
public import Silver.ScalarInitializerPackedCallees

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed
open Silver.ApplicationPackageOriginal.OriginalTools (Tools)

theorem CurrentTools.Reading.mainBounds {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
    (reading : CurrentTools.Reading ctx sources) : reading.original.main.BodyBounds := by
  let program := reading.program
  have typed := (program.history.physical_frames program.valid program.specified program.specAccepted
    program.bodyGuard program.complete).1
  have schema := program.packageResult.info.stateSchema_valid typed (Bool.and_eq_true_iff.mp program.complete).1
  exact reading.original.main.bodyBounds schema program.checked

/-- Each independent reading chooses its declarations, routines and Main
before execution. All reached operators use the stored String bounds and
every argument list reaches the process result covered by the tool contract. -/
structure CurrentTools.CheckedExecution {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
    {Artifact : Type} (tools : Tools Artifact) (reading : CurrentTools.Reading ctx sources)
    (artifact : Artifact) (steps : Nat) : Prop extends CurrentTools.Execution tools reading artifact steps where
  mainBounds : ∀ original : CurrentTools.Reading ctx sources, original.original.main.BodyBounds
  localCallees : ∀ original : CurrentTools.Reading ctx sources, original.original.main.declarations.ClosedCallees
  packageCallees : ∀ original : CurrentTools.Reading ctx sources, original.program.PackageCalleeBounds

theorem SourceLibraries.execution (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) {sources : ApplicationUnits.Bundle}
    (represented : sources.Representable) {Artifact : Type} {tools : Tools Artifact}
    (contract : CurrentTools.ToolContract (lib.context ambient) tools) :
    let ctx := lib.context ambient
    let actual := PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage
    (ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)).accepted = true →
      ∃ reading : CurrentTools.Reading ctx sources, ∃ artifact steps,
        CurrentTools.CheckedExecution tools reading artifact steps := by
  dsimp only
  intro accepted
  have admitted := lib.readers.admitted lib.outer lib.base lib.units lib.unitSource storage ambient sources represented accepted
  obtain ⟨reading, artifact, steps, execution⟩ := CurrentTools.admitted_execution contract admitted
  exact ⟨reading, artifact, steps, execution, fun original => original.mainBounds,
    fun original => original.original.main.declarations.closedCallees, fun original => original.program.packageCalleeBounds⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
