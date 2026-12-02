module

public import Silver.ScalarInitializerPackedObjectCalls
public import Silver.ScalarInitializerPackedCallees
public import Silver.ScalarInitializerPackedRoutineWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions
open PackageNative ConditionNative ConditionNative.Reached PackageObjectNative ControlNative.PackageBody
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ApplicationPackageFormalStorage ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows

/-- Each successful ordinary local iteration checks the name/type stages at
its own object cursor. The transition and stopping token come from the
installation's original LocalsAt trace. -/
inductive PackageObjectWalk (w : PhysicalWorkers) {file : OriginalFile} {length reader cells base h} :
    {s last : InitializationFrame} → LocalsAt (ordinaryCalls file length reader cells base)
      file.prefixBytes h h.catalog s last → Prop
  | done {s opening} : PackageObjectWalk w (LocalsAt.done s opening)
  | step {s last opening fresh advances tail}
      (operands : let c := PackagePhysical.calls file reader cells
        ∀ named typed, nameStep c (initial c file.prefixBytes s.frame h.signature.info true h.catalog) = some named →
          typeStep c named = some typed → PackageObjectCalls w file reader cells typed)
      (later : PackageObjectWalk w tail) :
      PackageObjectWalk w (LocalsAt.step s last opening fresh advances tail)

private theorem localWalkReaders {file : OriginalFile} {length reader cells base} {h : PackageHeader} {state final}
    (w : PhysicalLibrary) (original : file.Valid) (size : ValidText file.prefixBytes)
    (within : h.catalog.library.completed ≤ h.catalog.library.routines.length) (typed : h.catalog.library.Typed)
    (writes : CompletedFunctionWrites h.catalog.library)
    (walk : LocalsAt (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog state final)
    (before : ObjectFields file.prefixBytes h.signature.info state.frame) (first : file.first ≤ state.frame.position)
    (earlier : ∀ row ∈ h.signature.info.states, row.name.first < state.frame.position) : PackageObjectWalk w.toPhysicalWorkers walk := by
  induction walk with
  | done state opening => exact .done (s := state) (opening := opening)
  | step state final opening fresh advances rest ih =>
    have live := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances)
    exact .step (s := state) (last := final) (opening := opening) (fresh := fresh) (advances := advances) (tail := rest)
      (fun _ _ head kind => packageLocalStage (file := file) (h := h) w original size before first within typed writes head kind)
      (ih (local_object_domain size before earlier live) (Nat.le_trans first (Nat.le_of_lt advances))
        (fun row member => Nat.lt_trans (earlier row member) advances))

/-- The matched routine signature supplies the hidden object frame before
its first local declaration. Later object frames follow the native loop. -/
theorem installationObjectWalk {file : OriginalFile} {length reader cells base globals info env out specText specEnd seeds i constants}
    (physical : PhysicalLibrary) (original : file.Valid) (size : ValidText file.prefixBytes)
    (before : RoutineFrameFacts specText constants file.prefixBytes globals info) (started : file.first ≤ globals.position)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (within : (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.completed ≤
      (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.routines.length)
    (typed : (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.Typed)
    (writes : CompletedFunctionWrites (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library)
    (source : Installation.Original i file (ordinaryCalls file length reader cells base) globals info specText specEnd seeds env out) :
    PackageObjectWalk physical.toPhysicalWorkers (enteredLocals_source source.localsRead) := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have window : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have header := routineFrame_source rfl rfl rfl (states ▸ before.initial) window written present
  obtain ⟨_, retained, added⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written present
  have position : h.frame.position = h.signature.header.position := added.position.trans retained.position
  have fields : ObjectFields file.prefixBytes h.signature.info h.frame :=
    ⟨packageHeader_frame size before.framed before.typed,
      routineFrame_closed (calls := routineFrameReaders) rfl rfl before.tables present, header.source.scalarFields⟩
  exact localWalkReaders physical original size within typed writes _ fields
    (position ▸ Nat.le_trans started (Nat.le_of_lt order.progress)) header.source.statesBefore

/-- Each installed ordinary routine uses its own matched header and the
declarations and masks in its preceding catalogue. The specification seeds
are those selected by the program's original routine inventory. -/
def Program.OrdinaryLocalReaders {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (w : PhysicalWorkers) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  let c := ordinaryCalls file (bodyLength represented) reader imports.cells imports.ordinary
  ∀ row ∈ p.history.rows, ∀ (i : Installation) (env : Statements.Environment)
    (source : i.Original file c row.before.globals row.before.info (sources.prefix .packageSpecification)
      p.routineSource.specEnd (ApplicationPackageInitializers.specificationSeeds p.routineSource.specRows) env row.result),
    PackageObjectWalk w (enteredLocals_source source.localsRead)

/-- The same installation that selected the locals also selects every output
initializer and supplies the body context after the formals are stored. -/
def Program.OrdinaryInstallationReaders {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (w : PhysicalWorkers) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  let c := ordinaryCalls file (bodyLength represented) reader imports.cells imports.ordinary
  ∀ row ∈ p.history.rows, ∀ (i : Installation) (env : Statements.Environment)
    (source : i.Original file c row.before.globals row.before.info (sources.prefix .packageSpecification)
      p.routineSource.specEnd (ApplicationPackageInitializers.specificationSeeds p.routineSource.specRows) env row.result),
    PackageObjectWalk w (enteredLocals_source source.localsRead) ∧
      PackageCompletionReads w file (ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info) i

/-- Local and output initializers execute before the routine starts. At the
body and return, the scanner sees the declarations preceding that installation. -/
theorem Program.installationWorkers {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (physical : PhysicalLibrary)
    {row : RoutineRead} (member : row ∈ p.history.rows) {i : Installation} {env : Statements.Environment}
    (source : i.Original (.packed sources .packageBody)
      (ordinaryCalls (.packed sources .packageBody) (bodyLength represented) reader imports.cells imports.ordinary)
      row.before.globals row.before.info (sources.prefix .packageSpecification) p.routineSource.specEnd
      (ApplicationPackageInitializers.specificationSeeds p.routineSource.specRows) env row.result) :
    let w := physical.toPhysicalWorkers
    let file := OriginalFile.packed sources .packageBody
    let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
    (PackageObjectWalk w (enteredLocals_source source.localsRead) ∧ PackageCompletionReads w file h i) ∧
      (PrefixFacts row.before.info env.functions env.library → env.functions.locals = [] →
        InstalledBodyWorkers w file h i (env.functions.bodies (Packages.initialState row.before.info.stateSchema))) := by
  let file := OriginalFile.packed sources .packageBody
  let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
  let expression := MainPhysical.expression file
  let routines := ordinaryCalls file (bodyLength represented) reader imports.cells imports.ordinary
  let base := mixedUnitCalls reader expression routines
  obtain ⟨index, atRow⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨_, parsed, advance⟩ := (source_history (base := base) p.history.completions).2 index row atRow
  have present : (run expression routines file.prefixBytes row.before.globals row.before.info).globals.position ≠ 0 := by
    rw [show run expression routines file.prefixBytes row.before.globals row.before.info = row.result from parsed]
    exact Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advance)
  obtain ⟨room, signed, _, entered, _⟩ := accepted_arm present
  obtain ⟨before, _, started⟩ := (p.history.physical_frames p.valid p.specified p.specAccepted p.bodyGuard p.complete).2 row member
  have count := congrArg PackageBindings.Metadata.completed (readSignature_exec file.prefixBytes row.before.globals row.before.info true).retains_fields
  change h.signature.info.completed = row.before.info.completed at count
  have width : h.signature.info.routines.length = row.before.info.routines.length :=
    (readSignature_tables file.prefixBytes row.before.globals row.before.info).lengths.2
  have capacity : h.signature.info.completed ≤ h.signature.info.routines.length := by
    rw [count, width]
    exact Nat.le_of_lt room
  have size := specification_prefix_valid sources p.valid .packageBody
  have typed := (p.packedCataloguesTyped.2 row member).2.1
  have writes := (public_function_writes p).2 row member
  have initialized := installationCompletionReads (file := file) physical p.valid size before started signed entered capacity typed writes source
  refine ⟨⟨installationObjectWalk (file := file) physical p.valid size before started signed entered capacity typed writes source, initialized⟩, ?_⟩
  intro prior locals
  exact installationBodyWorkers (file := file) physical p.valid size before started room signed entered capacity
    prior locals typed writes initialized source

theorem Program.ordinaryInstallationReaders {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (physical : PhysicalLibrary) :
    p.OrdinaryInstallationReaders physical.toPhysicalWorkers :=
  fun _ member _ _ source => (p.installationWorkers physical member source).1

theorem Program.ordinaryLocalReaders {imports reader sources represented ambient answer}
    (p : Program imports reader sources represented ambient answer) (physical : PhysicalLibrary) :
    p.OrdinaryLocalReaders physical.toPhysicalWorkers :=
  fun row member i env source => (p.ordinaryInstallationReaders physical row member i env source).1

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
