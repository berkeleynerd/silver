module

public import Silver.ScalarInitializerCurrentTools
public import Silver.ProtectedMainBounds
public import Silver.ScalarInitializerPhysicalHeaderWalk
public import Silver.ScalarInitializerPhysicalBodySite
public import Silver.ScalarInitializerPackedReaderDeclarations
public import Silver.ScalarInitializerHeaderRoutineWorkers
public import Silver.ScalarExecutableMainCallees
public import Silver.ProtectedPhysicalCompletion
public import Silver.ScalarInitializerPackedObjectWalk

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ExpressionFunctions.PackageNative ConditionNative.Reached ControlNative.PackageBody
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageRoutineSources
open ApplicationPackageObjectRows ApplicationPackageRoutineClosedFrames
open ProtectedObjects

private theorem currentLocalWalk {file : OriginalFile} {length reader cells base} {h : PackageHeader} {state final}
    (physical : PhysicalLibrary) (original : file.Valid) (size : ValidText file.prefixBytes)
    (domain : WorkerScanner.PackageCompletion.Header file h)
    (walk : LocalsAt (ordinaryCalls file length reader cells base) file.prefixBytes h h.catalog state final)
    (before : ObjectFields file.prefixBytes h.signature.info state.frame) (first : file.first ≤ state.frame.position)
    (earlier : ∀ row ∈ h.signature.info.states, row.name.first < state.frame.position) :
    PackageObjectWalk physical.toPhysicalWorkers walk := by
  induction walk with
  | done state opening => exact .done (s := state) (opening := opening)
  | step state final opening fresh advances rest ih =>
    have live := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) advances)
    exact .step (s := state) (last := final) (opening := opening) (fresh := fresh) (advances := advances) (tail := rest)
      (fun _ _ head kind => packageLocalStage (file := file) (h := h) physical original size before first
        domain.within domain.typed domain.writes head kind)
      (ih (local_object_domain size before earlier live) (Nat.le_trans first (Nat.le_of_lt advances))
        (fun row member => Nat.lt_trans (earlier row member) advances))

/-- The same current installation fixes the physical object walk, two-pass
output initialization, complete body scan and return reader. Every scratch
object store is allowed, including unused backing cells. -/
structure InstallationWorkers (w : PhysicalWorkers) (file : OriginalFile)
    (length : file.prefixBytes.length ≤ maxSourceLength) (reader : BooleanElaboration.Native.Reader)
    (cells : ArrayBindings.InitializerCells.Storage) (base : OrdinaryCalls)
    (h : PackageHeader) (locals ready : InitializationFrame)
    (localRead : enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
      file.prefixBytes h h.catalog {frame := h.frame} = some locals) : Prop where
  declarations : PackageObjectWalk w (enteredLocals_source (ActionSource.current_locals.mp localRead))
  localsReturned : ∀ storage,
    enteredLocals (WorkerScanner.PackageCompletion.ordinary w file length reader cells storage base)
      file.prefixBytes h h.catalog {frame := h.frame} = some locals
  outputsReturned : ∀ storage,
    Completion.installOutputs (WorkerScanner.PackageCompletion.completionCalls w file length reader cells storage base)
      file.prefixBytes h h.catalog
      (begun (PackageReaders.completionCalls file length reader cells base).ordinary file.prefixBytes locals) = some ready
  body : ∀ storage,
    Completion.bodyScan (WorkerScanner.PackageCompletion.completionCalls w file length reader cells storage base)
      file.prefixBytes h ready =
      Completion.bodyScan (PackageReaders.completionCalls file length reader cells base) file.prefixBytes h ready
  returned :
    ∀ _storage : WorkerScanner.PackageCompletion.ObjectStorage,
    let calls := PackageReaders.completionCalls file length reader cells base
    let context := Completion.context calls h ready
    let out := Completion.bodyScan calls file.prefixBytes h ready
    out.scan.position ≠ 0 →
      WorkerScanner.PackageCompletion.returned w file file.prefixBytes context out.scan (mark h) h.catalog =
        ClosedPhysical.returned file file.prefixBytes context out.scan (mark h) h.catalog

theorem installationWorkers {file : OriginalFile} {length reader cells base h locals ready}
    (physical : PhysicalLibrary) (valid : file.Valid) (size : ValidText file.prefixBytes)
    (domain : WorkerScanner.PackageCompletion.Header file h)
    (localRead : enteredLocals (PackageReaders.completionCalls file length reader cells base).ordinary
      file.prefixBytes h h.catalog {frame := h.frame} = some locals)
    (outputRead : Completion.installOutputs (PackageReaders.completionCalls file length reader cells base)
      file.prefixBytes h h.catalog
      (begun (PackageReaders.completionCalls file length reader cells base).ordinary file.prefixBytes locals) = some ready)
    (frames : ActionSource.LocalFrames file h locals) (reached : ControlNative.PackageBody.Frame file h ready) :
    InstallationWorkers physical.toPhysicalWorkers file length reader cells base h locals ready localRead := by
  let c := PackageReaders.completionCalls file length reader cells base
  have first := domain.localFrame
  have opening := fixed_window (by decide : 0 < "begin".toList.length) frames.begins
  have outputs : WorkerScanner.PackageCompletion.LocalFrame file h (begun c.ordinary file.prefixBytes locals) :=
    ⟨⟨frames.objects.reader.at_position opening.2,
      ⟨⟨frames.objects.closed.dynamicFirst, frames.objects.closed.names, frames.objects.closed.arrayNames⟩,
        frames.objects.closed.pure⟩, frames.objects.fields⟩,
      Nat.le_trans frames.first (Nat.le_of_lt opening.1),
      fun row member => Nat.lt_trans (frames.source.source.statesBefore row member) opening.1⟩
  refine ⟨currentLocalWalk physical valid size domain (enteredLocals_source (ActionSource.current_locals.mp localRead))
      first.objects first.first first.earlier, ?_, ?_, ?_, ?_⟩
  · intro storage
    exact (WorkerScanner.PackageCompletion.locals_equal physical reader length cells storage base valid size domain
      {frame := h.frame} first).1.trans localRead
  · intro storage
    exact (WorkerScanner.PackageCompletion.outputs_equal physical storage base valid size domain outputs).trans outputRead
  · intro storage
    exact (WorkerScanner.PackageCompletion.scan_and_return physical storage base valid size domain reached).1
  · intro storage
    exact (WorkerScanner.PackageCompletion.scan_and_return physical storage base valid size domain reached).2

private theorem physicalHeader {file : OriginalFile} {globals info specText constants}
    (size : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText constants file.prefixBytes globals info)
    (header : ActionSource.HeaderSource file.prefixBytes globals info)
    (started : file.first ≤ globals.position) (room : info.completed < info.routines.length)
    (writes : CompletedFunctionWrites (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.info) :
    WorkerScanner.PackageCompletion.Header file (ExpressionFunctions.packageHeader file.prefixBytes globals info) := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  have framed := packageHeader_frame size history.reader history.typed
  have count := congrArg PackageBindings.Metadata.completed (readSignature_exec file.prefixBytes globals info true).retains_fields
  change h.signature.info.completed = info.completed at count
  have width : h.signature.info.routines.length = info.routines.length :=
    (readSignature_tables file.prefixBytes globals info).lengths.2
  refine ⟨⟨⟨framed, header.closed, header.frame.source.scalarFields⟩,
    header.cursor ▸ Nat.le_trans started (Nat.le_of_lt header.order.progress), header.frame.source.statesBefore⟩,
    ?_, readSignature_completion_typed size globals history.reader info history.typed, writes⟩
  change h.signature.info.completed ≤ h.signature.info.routines.length
  rw [count, width]
  exact Nat.le_of_lt room

private theorem actionWrites {expression calls text inner info rows final}
    (history : BodyFrame.Completions (Completion.step expression calls) text inner info rows final)
    (prior : CompletedFunctionWrites info) : ∀ row ∈ rows, CompletedFunctionWrites row.info := by
  induction history with
  | done | rejected => simp
  | next inside moved rest ih =>
    intro row member
    rcases List.mem_cons.mp member with rfl | later
    · exact prior
    · exact ih (WorkerScanner.PackageCompletion.next_writes prior
        (Nat.ne_of_gt (Nat.zero_lt_of_lt moved))) row later

theorem Reading.ordinaryWorkers {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) {row : RoutineRead} (member : row ∈ reading.program.sourceSuffix.rows)
    {i : OrdinaryRuntime.Installation} {env : Statements.Environment}
    (source : i.Original ctx.physical.toPhysicalWorkers (.packed sources .packageBody)
      (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      (ordinaryCalls (.packed sources .packageBody) (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      row.before.globals row.before.info (sources.prefix .packageSpecification) reading.program.specification
      reading.original.inventory.specified.seeds env row.result) :
    InstallationWorkers ctx.physical.toPhysicalWorkers (.packed sources .packageBody) (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
      (ExpressionFunctions.packageHeader (sources.prefix .packageBody) row.before.globals row.before.info)
      i.locals i.ready source.localsRead := by
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let base := PackageReaders.unitCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  have size := specification_prefix_valid sources reading.valid .packageBody
  have original := (reading.program.suffix_sources reading.valid).2 row member
  have positive := OrdinarySource.current_routine_positive (base := base)
    (expression := MainPhysical.expression file) (calls := calls) reading.program.sourceSuffix.completions row member
  have header := OrdinarySource.header_source original.1.frame positive
  have writes := OrdinarySource.current_routine_function_writes (base := base)
    (expression := MainPhysical.expression file) (calls := calls)
    reading.program.sourceSuffix.completions reading.program.complete row member
  have domain := physicalHeader (file := file) size original.1 header original.2.2 (Completion.accepted_arm positive).1 writes
  have framed := packageHeader_frame size original.1.reader original.1.typed
  have locals := ActionSource.header_local_frames (file := file) size header framed original.2.2 source.localsRead
  have reached := OrdinarySource.reached_frame locals size domain.typed
    (header.states ▸ original.1.declarations) (header.states ▸ original.1.bounds) source.outputsRead source.valid
  exact installationWorkers (file := file) ctx.physical reading.valid size domain source.localsRead source.outputsRead locals reached

theorem Reading.actionWorkers {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) {saved inner rows ended}
    (entry : BodyFrame.Entry (sources.prefix .packageBody) reading.program.actionOuter.globals
      reading.program.actionOuter.info saved inner)
    (history : BodyFrame.Completions (Completion.step (MainPhysical.expression (.packed sources .packageBody))
      (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary))
      (sources.prefix .packageBody) inner saved rows ended)
    (live : ended.globals.position ≠ 0) {row : BodyFrame.OperationRow} (member : row ∈ rows)
    {i : ActionRuntime.Installation} {env : Statements.Environment}
    (source : i.Original (.packed sources .packageBody)
      (PackageReaders.completionCalls (.packed sources .packageBody) (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      (ordinaryCalls (.packed sources .packageBody) (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      row (sources.prefix .packageSpecification) reading.program.specification
      reading.original.inventory.specified.seeds env) :
    InstallationWorkers ctx.physical.toPhysicalWorkers (.packed sources .packageBody) (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
      (ExpressionFunctions.packageHeader (sources.prefix .packageBody) row.before row.info)
      i.locals i.ready source.localsRead := by
  let file := OriginalFile.packed sources .packageBody
  have size := specification_prefix_valid sources reading.valid .packageBody
  have original := reading.program.action_row_sources reading.valid entry history live row member
  have zero : saved.completed = 0 := entry.name ▸ entry.empty
  obtain ⟨inside, selected, progress, _⟩ := (history.accepted live (by omega)).2.2 row member
  have operation := Completion.operation_of_row inside selected progress
  have positive : (Completion.run (MainPhysical.expression file)
      (PackageReaders.completionCalls file (bodyLength reading.represented) ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      file.prefixBytes row.before row.info).globals.position ≠ 0 := by
    have same : row.result = Completion.run (MainPhysical.expression file)
        (PackageReaders.completionCalls file (bodyLength reading.represented)
          ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
        file.prefixBytes row.before row.info := selected
    exact same ▸ (Nat.ne_of_gt (Nat.zero_lt_of_lt progress))
  have header := ActionSource.operation_header_source operation original.frame
  have start := ActionRuntime.completion_starts history (reading.program.action_entry_first reading.valid entry) row member
  have writes := OrdinarySource.header_function_writes (text := file.prefixBytes)
    (globals := row.before) (actionWrites history (by
    intro index positive bounded kind
    rw [zero] at bounded
    omega) row member)
  have domain := physicalHeader (file := file) size original header start (Completion.accepted_arm positive).1 writes
  have locals := ActionSource.header_local_frames (file := file) size header (packageHeader_frame size original.reader original.typed)
    start source.localsRead
  have reached := locals.reached size domain.typed (header.states ▸ original.declarations)
    (header.states ▸ original.bounds) source.source.block.locked source.outputsRead source.valid
  exact installationWorkers (file := file) ctx.physical reading.valid size domain source.localsRead source.outputsRead locals reached

def Reading.PackageExpressionCalls {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : Prop :=
  let file := OriginalFile.packed sources .packageBody
  ∀ row ∈ reading.program.sourceSuffix.rows,
    let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
    selected file.prefixBytes h →
    let a := expressionInputs file h
    let flow := ActiveFlow.initial h.context.scalarNames (Predicate.initialFacts h.context.hasArguments)
    NativeBody.implementation.eval file.prefixBytes (ctx.physical.inputCalls file a flow) (mark h)
      (fixedAfter file.prefixBytes h.frame.position "(" false) =
      MainPhysical.expression file file.prefixBytes h.context h.frame.position (mark h) h.catalog

theorem Reading.packageExpressionCalls {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : reading.PackageExpressionCalls := by
  dsimp only [Reading.PackageExpressionCalls]
  intro row member _chosen
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  let base := PackageReaders.unitCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  have size := specification_prefix_valid sources reading.valid .packageBody
  have original := (reading.program.suffix_sources reading.valid).2 row member
  have positive := OrdinarySource.current_routine_positive (base := base)
    (expression := MainPhysical.expression file) (calls := calls) reading.program.sourceSuffix.completions row member
  have header := OrdinarySource.header_source original.1.frame positive
  have writes := OrdinarySource.current_routine_function_writes (base := base)
    (expression := MainPhysical.expression file) (calls := calls)
    reading.program.sourceSuffix.completions reading.program.complete row member
  have domain := physicalHeader (file := file) size original.1 header original.2.2 (Completion.accepted_arm positive).1 writes
  exact physicalExpression ⟨ctx.physical⟩ _ reading.valid size domain.localFrame.objects.reader domain.localFrame.first
    domain.within domain.typed domain.writes

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ExpressionFunctions.PackageNative ConditionNative.Reached MainWalk
open ApplicationPackageDeclarations ApplicationPackages

attribute [local irreducible] fromHeader MainPhysical.packageHeader packageArguments fullMainScan

theorem Reading.mainBounds {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : reading.original.main.BodyBounds := by
  have typed := (reading.program.native_domains reading.valid).2.2
  have schema := reading.program.body.info.stateSchema_valid typed
    (PackageBindings.completeMetadata_valid reading.program.complete)
  exact reading.original.main.bodyBounds schema reading.original.inventory.ready

def Reading.MainRoutineReads {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : Prop :=
  Single.HeaderRoutineCursors ctx.physical.toPhysicalWorkers reading.original.main.declarations.path ∧
    ∀ routines, HeaderRoutines reading.original.main.declarations.path routines → ∀ routine ∈ routines,
      Single.RoutineWorkers ctx.physical.toPhysicalWorkers
        (originalMain (.packed sources .mainBody) reading.program.body.info.stateSchema .empty {}
          reading.original.main.option reading.program.body.info) routine

theorem Reading.mainRoutineReads {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : reading.MainRoutineReads := by
  obtain ⟨_, chosen⟩ := reading.original.main.declarations.closedCallees.1
  have legal := specification_prefix_valid sources reading.valid .mainBody
  exact ⟨(Single.DeclarationPath.routineWalk chosen ctx.physical reading.valid legal).1,
    fun routines source => Single.DeclarationPath.routineWorkers source ctx.physical reading.valid legal⟩

theorem Reading.physicalHeaders {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) :
    SelectedHeaderCalls ctx.physical.toPhysicalWorkers reading.original.main.declarations.path := by
  let info := reading.program.body.info
  have full : info.completed = info.routines.length := PackageBindings.completeMetadata_count reading.program.complete
  have valid := specification_prefix_valid sources reading.valid .mainBody
  have libraryTyped := (reading.program.native_domains reading.valid).2.2
  have writes := completed_function_writes reading.program.complete
  apply reading.original.main.declarations.path.physicalHeaders _ reading.valid
    (fun _ _ _ => (by decide : (Integer.Interval.singleton 0).Bounded))
  intro selection prog cursor args stores frame ready fit typed
  let catalog := mainCatalog cursor.parser info
  let rows := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment info)
  exact headerReaders ctx.physical (file := .packed sources .mainBody) (ctx := prog.context)
    (state := cursor.parser) (before := cursor.facts) (args := args) (stores := stores)
    reading.valid valid frame.valid ready.objects fit typed catalog
    (signatureRows catalog cursor.parser.arrayNames.types) rows emptyFrame frame.valid.functions ready.objects.subtypes
    (Nat.le_of_eq full) libraryTyped Visibility.FormalNamesTyped.empty (signatureRows_match ..)
    (CatalogDeclarations.packageRows_summaries _)
    (CatalogDeclarations.physicalDeclarations catalog _ (Nat.le_of_eq full) writes)

theorem Reading.bodyEntryReaders {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) :
    let file := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers ctx.imports.main) sources
      reading.program.specification.exports reading.program.body.info
    let start := packageBody sources read
    BodyReaders ctx.physical.toPhysicalWorkers file (Adapter.contextOf start)
      (mainCatalog start.state reading.program.body.info) (bodyOf start).facts := by
  let info := reading.program.body.info
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers ctx.imports.main) sources reading.program.specification.exports info
  let start := packageBody sources read
  let context := Adapter.contextOf start
  let catalog := mainCatalog start.state info
  let entries := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment info)
  have full : info.completed = info.routines.length := PackageBindings.completeMetadata_count reading.program.complete
  have typed := (reading.program.native_domains reading.valid).2.2
  have domains := reading.program.mainDomains reading.valid
  have earlier := ApplicationPackageMain.metadata_states_before_main
    (PackageBindings.completeMetadata_valid reading.program.complete)
  rw [domains.2.2.2] at earlier
  have began := reading.original.main.declarations.replay [] (reading.original.main.initialFit [])
  have framed : StatementFrame file start info := began.statementFrame typed earlier read.control.assignedInFunctions false
  exact bodyReaders ctx.physical (file := file) context catalog (signatureRows catalog context.arrayTypes) entries emptyFrame
    reading.valid (specification_prefix_valid sources reading.valid .mainBody) (Adapter.context_valid _ start framed.valid)
    rfl framed.sizes framed.valid.base.functions framed.valid.base.2.2.2.2.2.2.2.1 (Nat.le_of_eq full) typed
    Visibility.FormalNamesTyped.empty (signatureRows_match ..) (CatalogDeclarations.packageRows_summaries _)
    (CatalogDeclarations.physicalDeclarations catalog _ (Nat.le_of_eq full) (completed_function_writes reading.program.complete))
    _ (Adapter.initial_flow_valid _ start framed.valid)

/-- The full checked native tree is the tree retained by this Main reading;
getters and acquiring calls stay in the same statement inventory. -/
def Reading.MainStatementWorkers {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : Prop :=
  let file := OriginalFile.packed sources .mainBody
  let info := reading.program.body.info
  let start := packageBody sources (packageDeclarations (bodyHelpers ctx.imports.main) sources
    reading.program.specification.exports info)
  let scope := statementScope file start info
  let tables := ControlNative.Ordinary.atCatalog (fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes)
    scope.catalog (reading.original.main.final.functions.bodies (initialState info.stateSchema))
  let machine := statementMachine file (Adapter.contextOf start) tables
  let out := fullMainScan file start info
  Predicate.Native.ValidFlow (Adapter.contextOf start) out.scan.facts ∧
    ControlNative.Application.FullCheckedSourceTrace ctx.physical.toPhysicalWorkers machine scope
      (applicationOf (bodyOf start)) out reading.original.main.code

theorem Reading.mainStatementWorkers {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : reading.MainStatementWorkers := by
  let info := reading.program.body.info
  let file := OriginalFile.packed sources .mainBody
  let read := packageDeclarations (bodyHelpers ctx.imports.main) sources reading.program.specification.exports info
  let start := packageBody sources read
  let scope := statementScope file start info
  let tables := fun cat => CatalogDeclarations.lookup cat scope.ctx.arrayTypes
  let machine := statementMachine file (Adapter.contextOf start) tables
  let site : ControlNative.Application.Invocation := ⟨.tail .endOnly true, scope, applicationOf (bodyOf start)⟩
  have domains := reading.program.mainDomains reading.valid
  have earlier := ApplicationPackageMain.metadata_states_before_main
    (PackageBindings.completeMetadata_valid reading.program.complete)
  rw [domains.2.2.2] at earlier
  have began := reading.original.main.declarations.replay [] (reading.original.main.initialFit [])
  have framed : StatementFrame file start info :=
    began.statementFrame domains.2.2.1 earlier read.control.assignedInFunctions false
  have entry := framed.fullEntry ctx.physical reading.valid
    (specification_prefix_valid sources reading.valid .mainBody)
    (Nat.le_of_eq (PackageBindings.completeMetadata_count reading.program.complete))
    (completed_function_writes reading.program.complete) tables (fun _ => rfl)
  have equal : fullMainScan file start info = ControlNative.Application.fullScan machine site := by
    unfold fullMainScan fullStatementTail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    rfl
  have live : (fullMainScan file start info).scan.position ≠ 0 :=
    fixedAfter_nonzero (fixedAfter_nonzero (fixedAfter_nonzero reading.original.completed.ended))
  have result := ControlNative.Application.fullScan_result ctx.physical machine site
    (fun _ => rfl) machine.layout entry (equal ▸ live)
  refine ⟨?_, reading.original.main.original.anchored⟩
  change Predicate.Native.ValidFlow (machine.native scope) (fullMainScan file start info).scan.facts
  rw [equal]
  exact result.1.ready.flow

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Compose Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open ExpressionFunctions.PackageNative ConditionNative.Reached MainWalk
open ApplicationPackageDeclarations ApplicationPackages ApplicationPackageBodies
open ProtectedObjects

/-- Every physical statement and installation uses the worker library retained
by this context. Package quantifiers follow this reading's actual rows and
initializer seeds, including routines never called by Main. -/
structure Reading.PhysicalReads {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : Prop where
  packageExpressions : reading.PackageExpressionCalls
  ordinaryInstallations :
    let file := OriginalFile.packed sources .packageBody
    let length := bodyLength reading.represented
    let reader := ctx.booleans.condition
    let calls := PackageReaders.completionCalls file length reader ctx.imports.cells ctx.imports.ordinary
    ∀ row ∈ reading.program.sourceSuffix.rows, ∀ (i : OrdinaryRuntime.Installation) env,
      ∀ source : i.Original ctx.physical.toPhysicalWorkers file calls
        (ControlNative.PackageBody.ordinaryCalls file length reader ctx.imports.cells ctx.imports.ordinary)
        row.before.globals row.before.info (sources.prefix .packageSpecification) reading.program.specification
        reading.original.inventory.specified.seeds env row.result,
      InstallationWorkers ctx.physical.toPhysicalWorkers file length reader ctx.imports.cells ctx.imports.ordinary
        (ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info)
        i.locals i.ready source.localsRead
  actionInstallations :
    let file := OriginalFile.packed sources .packageBody
    let length := bodyLength reading.represented
    let reader := ctx.booleans.condition
    let calls := PackageReaders.completionCalls file length reader ctx.imports.cells ctx.imports.ordinary
    ∀ saved inner rows ended,
      BodyFrame.Entry file.prefixBytes reading.program.actionOuter.globals reading.program.actionOuter.info saved inner →
      BodyFrame.Completions (Completion.step (MainPhysical.expression file) calls) file.prefixBytes inner saved rows ended →
      ended.globals.position ≠ 0 → ∀ row ∈ rows, ∀ (i : ActionRuntime.Installation) env,
      ∀ source : i.Original file calls
        (ControlNative.PackageBody.ordinaryCalls file length reader ctx.imports.cells ctx.imports.ordinary)
        row (sources.prefix .packageSpecification) reading.program.specification
        reading.original.inventory.specified.seeds env,
      InstallationWorkers ctx.physical.toPhysicalWorkers file length reader ctx.imports.cells ctx.imports.ordinary
        (ExpressionFunctions.packageHeader file.prefixBytes row.before row.info) i.locals i.ready source.localsRead
  mainRoutines : reading.MainRoutineReads
  mainStatements : reading.MainStatementWorkers
  mainHeaders : SelectedHeaderCalls ctx.physical.toPhysicalWorkers reading.original.main.declarations.path
  mainBodyEntry :
    let file := OriginalFile.packed sources .mainBody
    let read := packageDeclarations (bodyHelpers ctx.imports.main) sources
      reading.program.specification.exports reading.program.body.info
    let start := packageBody sources read
    BodyReaders ctx.physical.toPhysicalWorkers file (Adapter.contextOf start)
      (mainCatalog start.state reading.program.body.info) (bodyOf start).facts

theorem Reading.physicalReads {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : reading.PhysicalReads := by
  refine ⟨reading.packageExpressionCalls, ?_, ?_, reading.mainRoutineReads,
    reading.mainStatementWorkers, reading.physicalHeaders, reading.bodyEntryReaders⟩
  · dsimp only
    intro row member i env source
    exact reading.ordinaryWorkers member source
  · dsimp only
    intro saved inner rows ended entry history live row member i env source
    exact reading.actionWorkers entry history live member source

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
