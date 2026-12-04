module

public import Silver.ScalarInitializerPackedImportModel
public import Silver.ScalarExecutableMainBounds
public import Silver.ScalarInitializerPackedExpressionRows
public import Silver.ScalarInitializerPackedMainHeaders
public import Silver.ScalarInitializerPackedRoutineWalk
public import Silver.ScalarInitializerHeaderRoutineWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Predicate Occurrence Occurrence.Mixed MainWalk ConditionNative.Reached
open Silver.ApplicationPackageOriginal.OriginalTools (Tools)

attribute [local irreducible] fromHeader MainPhysical.packageHeader packageArguments mainScan

theorem CurrentTools.Reading.mainBounds {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
    (reading : CurrentTools.Reading ctx sources) : reading.original.main.BodyBounds := by
  let program := reading.program
  have typed := (program.history.physical_frames program.valid program.specified program.specAccepted
    program.bodyGuard program.complete).1
  have schema := program.packageResult.info.stateSchema_valid typed (Bool.and_eq_true_iff.mp program.complete).1
  exact reading.original.main.bodyBounds schema program.checked

/-- The actual Main header cursor fixes each declared routine's preceding
tables and body workers, including local routines which Main never invokes. -/
def MainRoutineReads (w : PhysicalWorkers) {file schema globals bits library header arguments option final rows checks}
    (path : DeclarationPath file schema globals bits library header arguments option final rows checks) : Prop :=
  Single.HeaderRoutineCursors w path ∧
    ∀ routines, HeaderRoutines path routines → ∀ routine ∈ routines,
      Single.RoutineWorkers w (originalMain file schema globals bits option library) routine

/-- A single accepted reading fixes the package rows, the Main declaration
path and the original body entry at which these workers are invoked. -/
structure Program.Reading.PhysicalReads {imports reader sources represented ambient answer}
    {program : Program imports reader sources represented ambient answer} (reading : program.Reading)
    (r : PackedReaders) : Prop where
  packageExpressions : program.PackageExpressionCalls r
  ordinaryInstallations : program.OrdinaryInstallationReaders r.physical.toPhysicalWorkers
  packageRoutineBodies : RoutineBodyWalk r.physical.toPhysicalWorkers program.routineSource.chain
  mainRoutines : MainRoutineReads r.physical.toPhysicalWorkers reading.main.declarations.path
  mainStatements : reading.MainStatementWorkers r.physical.toPhysicalWorkers
  mainHeaders : SelectedHeaderCalls r.physical.toPhysicalWorkers reading.main.declarations.path
  mainBodyEntry : let file := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers imports.main) sources program.specification.exports program.packageResult.info
    let start := packageBody sources read
    BodyReaders r.physical.toPhysicalWorkers file (Adapter.contextOf start)
      (mainCatalog start.state program.packageResult.info) (bodyOf start).facts

theorem Program.Reading.physicalReads {imports reader sources represented ambient answer}
    {program : Program imports reader sources represented ambient answer} (reading : program.Reading)
    (r : PackedReaders) : reading.PhysicalReads r := by
  obtain ⟨_, chosen⟩ := reading.main.declarations.closedCallees.1
  have legal := ApplicationPackageDeclarations.specification_prefix_valid sources program.valid .mainBody
  refine ⟨program.packageExpressionCalls r, program.ordinaryInstallationReaders r.physical,
    program.routineBodyWorkers r.physical, ⟨?_, ?_⟩, reading.mainStatementWorkers r,
    reading.physicalHeaders r, reading.bodyEntryReaders r⟩
  · exact (Single.DeclarationPath.routineWalk chosen r.physical program.valid legal).1
  · intro routines source
    exact Single.DeclarationPath.routineWorkers source r.physical program.valid legal

theorem Program.Reading.PhysicalReads.ordinaryLocals {imports reader sources represented ambient answer}
    {program : Program imports reader sources represented ambient answer} {reading : program.Reading} {r : PackedReaders}
    (reads : reading.PhysicalReads r) : program.OrdinaryLocalReaders r.physical.toPhysicalWorkers :=
  fun row member i env source => (reads.ordinaryInstallations row member i env source).1

/-- Each independent reading chooses its declarations, routines and Main
before execution. All reached operators use the stored String bounds and
every argument list reaches the process result covered by the tool contract. -/
structure CurrentTools.CheckedExecution {ctx : CurrentTools.Context} {sources : ApplicationUnits.Bundle}
    {Artifact : Type} (tools : Tools Artifact) (reading : CurrentTools.Reading ctx sources)
    (artifact : Artifact) (steps : Nat) (readers : PackedReaders) : Prop extends CurrentTools.Execution tools reading artifact steps where
  mainBounds : ∀ original : CurrentTools.Reading ctx sources, original.original.main.BodyBounds
  localCallees : ∀ original : CurrentTools.Reading ctx sources, original.original.main.declarations.ClosedCallees
  packageCallees : ∀ original : CurrentTools.Reading ctx sources, original.program.PackageCalleeBounds
  packageContext : ∀ original : CurrentTools.Reading ctx sources, original.program.OriginalUnitIOLoaded
  physicalReads : ∀ original : CurrentTools.Reading ctx sources, original.original.PhysicalReads readers

theorem SourceLibraries.execution (lib : SourceLibraries) (ambient : ApplicationNative.Locals)
    (storage : ApplicationPackageSourceBridge.WrapperStorage) {sources : ApplicationUnits.Bundle}
    (represented : sources.Representable) {Artifact : Type} {tools : Tools Artifact}
    (contract : CurrentTools.ToolContract (lib.context ambient) tools) :
    let ctx := lib.context ambient
    let actual := PackedNative.callees lib.outer lib.base lib.units lib.readers.static.condition sources represented storage
    (ApplicationAdmission.Native.analyzeBody.eval actual (ctx.locals sources)).accepted = true →
      ∃ reading : CurrentTools.Reading ctx sources, ∃ artifact steps,
        CurrentTools.CheckedExecution tools reading artifact steps lib.readers := by
  dsimp only
  intro accepted
  have admitted := lib.readers.admitted lib.outer lib.base lib.units lib.unitSource storage ambient sources represented accepted
  obtain ⟨reading, artifact, steps, execution⟩ := CurrentTools.admitted_execution contract admitted
  exact ⟨reading, artifact, steps, execution, fun original => original.mainBounds,
    fun original => original.original.main.declarations.closedCallees, fun original => original.program.packageCalleeBounds,
    fun original => original.program.original_unit_ioLoaded,
    fun original => original.original.physicalReads lib.readers⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
