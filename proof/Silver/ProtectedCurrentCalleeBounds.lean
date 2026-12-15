module

public import Silver.ScalarInitializerCurrentTools
public import Silver.ScalarInitializerPackedCalleeInstallation
public import Silver.ProtectedExecutableOperands

@[expose] public section

namespace Silver.ScalarFunctions.Occurrence.Mixed.Executable
open Compose Compose.Expressions Predicate Packages Initializers ApplicationPackages ControlBlocks
open ExpressionFunctions ExpressionFunctions.PackageNative ControlNative ControlNative.PackageBody
open ApplicationPackageDeclarations ApplicationPackageBodies ApplicationPackageFrameLayout
open ProtectedObjects

/-- Closing a full source block includes the protected getter and acquiring
procedure cases, with every original nested actual preserved. -/
theorem fullBlockClosed {file ctx catalog bodies layout lengths before code after}
    (source : Full.Composition file ctx catalog bodies layout lengths before code after)
    (sites : BlockSites file ctx code) (closed : ClosedTextContext ctx) : ClosedBlock ctx.procedureEffects code := by
  induction source with
  | empty => trivial
  | basic head _ tail =>
    exact ⟨(blockClosed (layout := layout) (.basic head .empty) ⟨sites.1, trivial⟩ closed).1, tail sites.2 closed⟩
  | procedure head _ tail =>
    exact ⟨fun p v member => (sites.1 _ member (argumentBounded head member)).closed closed, tail sites.2 closed⟩
  | getter head _ _ _ tail => exact ⟨sites.1.closed closed, tail sites.2 closed⟩
  | @acquiring site physical id position lengths rest after trace head _ _ _ _ tail =>
    refine ⟨?_, tail sites.2 closed⟩
    intro p v member
    have bounded : p ≤ file.prefixBytes.length + 1 := by
      change ProcedureCall.Argument.expression p v ∈
        (ApplicationBasic.procedureStatement site id position trace).payload.inputs at member
      unfold ApplicationBasic.procedureStatement at member
      rw [ProcedureCall.originalStatement_payload] at member
      exact trace.argumentBounded head.context member
    exact (sites.1 _ member bounded).closed closed
  | conditional _ _ _ _ _ _ _ _ yes no tail =>
    exact ⟨sites.1.closed closed, yes sites.2.1 closed, no sites.2.2.1 closed, tail sites.2.2.2 closed⟩
  | @iteration ctx inner lengths innerLengths before bodyInput bodyAfter joined after index header body rest
      operands checked analysis names readers enters _ exits _ _ inside tail =>
    refine ⟨?_, sites.1.2.2 ▸ inside sites.2.2.1 (sites.1.2.1 closed), tail sites.2.2.2 closed⟩
    cases header with
    | counted => exact ⟨sites.2.1.1.closed closed, sites.2.1.2.closed closed⟩
    | range | array => trivial

theorem currentOutputClosed {file ctx catalog static facts p formal value acquired}
    (source : OrdinaryOutputs.ValueAt file ctx catalog static facts p formal value acquired)
    (bounded : p ≤ file.prefixBytes.length + 1) (closed : ClosedTextContext ctx) : ClosedInput value.value := by
  cases source with
  | scalar _ read => exact (nativeInputSites bounded read).closed closed
  | getter read _ =>
    apply ExpressionSites.closed (frame := closed)
    apply ((Getter.read_iff bounded).mp read).expressionSites bounded
    intro formal position value bound original
    exact nativeInputSites bound (((OrdinaryOutputs.inputs file ctx catalog static facts).recognizes
      formal position value bound).mpr original)

theorem currentOutputsClosed {file info catalog static indices s rows out}
    (source : OrdinaryOutputs.OutputsAt file info catalog static indices s rows out)
    (closed : ClosedTextContext (context s)) :
    ∀ row ∈ rows.map OrdinaryOutputs.Row.original, ClosedInput row.input.value := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih closed
  | @add i rest s next rows out v acquired original _ ih =>
    have bounded : outputStart file.prefixBytes s ≤ file.prefixBytes.length + 1 :=
      fixedAfter_result_bound _ _ ":=" false (by decide)
    have head := currentOutputClosed original.valueSource bounded closed
    have moved := congrArg (fun q => procedurePrefixContext q 0) original.fields
    have fields : context next = context s := moved
    exact List.forall_mem_cons.mpr ⟨head, ih (fields.symm ▸ closed)⟩

/-- The complete Current ordinary installation closes every declaration,
scalar/getter output initializer, full body statement and optional return. -/
theorem currentInstallationClosed {file : OriginalFile} {length reader cells base globals info env out}
    {specText specResult seeds i constants workers}
    (size : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText constants file.prefixBytes globals info)
    (header : ActionSource.HeaderSource file.prefixBytes globals info)
    (started : file.first ≤ globals.position)
    (source : OrdinaryRuntime.Installation.Original i workers file
      (PackageReaders.completionCalls file length reader cells base)
      (ordinaryCalls file length reader cells base) globals info specText specResult seeds env out) :
    ClosedPackageCode i.code := by
  let h := packageHeader file.prefixBytes globals info
  have framed := packageHeader_frame size history.reader history.typed
  have locals := ActionSource.header_local_frames size header framed started source.localsRead
  have metadata := readSignature_completion_typed size globals history.reader info history.typed
  have reached := OrdinarySource.reached_frame locals size metadata
    (header.states ▸ history.declarations) (header.states ▸ history.bounds) source.outputsRead source.valid
  have declarations := packageLocalsClosed size (enteredLocals_source (ActionSource.current_locals.mp source.localsRead))
    source.prelude.declarations ⟨framed, header.closed, header.frame.source.scalarFields⟩ header.frame.source.statesBefore
  have before : ClosedTextContext (context (begun (ordinaryCalls file length reader cells base) file.prefixBytes i.locals)) := by
    refine ⟨locals.objects.closed.pure, ?_, locals.objects.closed.names⟩
    change decide (i.locals.frame.dynamicFirst ≠ 0) = false
    simp only [locals.objects.closed.dynamicFirst, ne_eq, not_true_eq_false, decide_false]
  obtain ⟨rows, final, same, outputSource, _⟩ := source.prelude.outputs
  have outputs : ∀ row ∈ i.code.init.outputs, ClosedInput row.input.value := by
    rw [same]
    exact currentOutputsClosed outputSource before
  have closed : ClosedTextContext (bodyContext h i.ready) :=
    ⟨reached.closed_body_context.pure, reached.closed_body_context.noArguments, reached.closed_body_context.noNames⟩
  have model : ((bodyMachine file h i.ready (env.functions.bodies (initialState info.stateSchema))).native
      (scope file h i.ready)).model = bodyContext h i.ready :=
    congrArg (fun c : ParseContext => {c with scalarNames := (bodyContext h i.ready).scalarNames})
      (ClosedPhysical.nativeContext_model (bodyContext h i.ready) closed.noArguments)
  have mode : i.code.result.isNone = (bodyContext h i.ready).procedureEffects := by
    have terminal := source.source.returned
    generalize resultEq : i.code.result = result at terminal ⊢
    cases terminal with
    | function kind _ =>
      change h.item.kind = .function at kind
      simp [bodyContext, kind]
    | procedure kind _ _ =>
      change h.item.kind = .procedure at kind
      simp [bodyContext, kind]
  refine ⟨declarations, outputs, ?_, ?_⟩
  · rw [mode]
    exact fullBlockClosed source.source.original.source
      (fullApplicationBodySites (fun _ => rfl) model source.source.original.anchored.source) closed
  · intro v chosen
    have terminal := source.source.returned
    rw [chosen] at terminal
    cases terminal with
    | function _ returned => exact returnClosed closed returned.source

theorem ClosedBlock.of_noEffects {code} (closed : ClosedBlock false code) (effects : Bool) :
    ClosedBlock effects code := by
  induction code with
  | empty => trivial
  | basic stmt rest ih =>
    refine ⟨?_, ih closed.2⟩
    have head := closed.1
    cases stmt <;> simp only [ClosedStatement] at head ⊢
    all_goals first | exact head | trivial | exact False.elim (Bool.noConfusion head) | exact False.elim (Bool.noConfusion head.1)
  | procedure call rest ih => exact ⟨closed.1, ih closed.2⟩
  | conditional arm yes no rest iy ino ir => exact ⟨closed.1, iy closed.2.1, ino closed.2.2.1, ir closed.2.2.2⟩
  | iteration _ _ header body rest ib ir => exact ⟨closed.1, ib closed.2.1, ir closed.2.2⟩

private theorem actionOutputsClosed {file info catalog static indices s rows out}
    (source : OutputsAt file info catalog static indices s rows out) (closed : ClosedTextContext (context s)) :
    ∀ row ∈ rows, ClosedInput row.input.value := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih closed
  | @add i rest s next rows out v original _ ih =>
    have bounded := fixedAfter_result_bound file.prefixBytes
      (nameAfter file.prefixBytes (skipAt file.prefixBytes s.frame.position)) ":=" false (by decide)
    have value := (nativeInputSites (file := file) (ctx := context s) (catalog := catalog)
      (policy := NativeInput.ordinary) (facts := procedurePrefixFacts s.frame 0)
      (model := (context s).flow) (bodies := static) (formal := procedurePrefixFormal (outputFormal (info.parameterAt i)))
      (operand := v) bounded original.read).closed closed
    have moved := congrArg (fun q => procedurePrefixContext q 0) original.fields
    have fields : context next = context s := moved
    exact List.forall_mem_cons.mpr ⟨value, ih (fields.symm ▸ closed)⟩

/-- An action keeps its disabled-effect frame. Its declarations, output
actuals, branches and return are closed even when it is never invoked. -/
theorem currentActionClosed {file : OriginalFile} {length reader cells base row env}
    {specText specResult seeds i constants}
    (size : ValidText file.prefixBytes)
    (history : ActionSource.RoutineSources specText constants file.prefixBytes row.before row.info)
    (header : ActionSource.HeaderSource file.prefixBytes row.before row.info)
    (started : file.first ≤ row.before.position)
    (source : ActionRuntime.Installation.Original i file
      (PackageReaders.completionCalls file length reader cells base)
      (ordinaryCalls file length reader cells base) row specText specResult seeds env) :
    ClosedPackageCode i.code := by
  let h := packageHeader file.prefixBytes row.before row.info
  let calls := PackageReaders.completionCalls file length reader cells base
  have framed := packageHeader_frame size history.reader history.typed
  have locals := ActionSource.header_local_frames size header framed started source.localsRead
  have metadata := readSignature_completion_typed size row.before history.reader row.info history.typed
  have locked := source.source.block.locked
  have reached := locals.reached size metadata (header.states ▸ history.declarations)
    (header.states ▸ history.bounds) locked source.outputsRead source.valid
  have declarations := packageLocalsClosed size (enteredLocals_source (ActionSource.current_locals.mp source.localsRead))
    source.prelude.declarations ⟨framed, header.closed, header.frame.source.scalarFields⟩ header.frame.source.statesBefore
  have before : ClosedTextContext (context (begun (ordinaryCalls file length reader cells base) file.prefixBytes i.locals)) := by
    refine ⟨locals.objects.closed.pure, ?_, locals.objects.closed.names⟩
    change decide (i.locals.frame.dynamicFirst ≠ 0) = false
    simp only [locals.objects.closed.dynamicFirst, ne_eq, not_true_eq_false, decide_false]
  obtain ⟨_, outputSource, _⟩ := source.prelude.outputs
  have outputs := actionOutputsClosed outputSource before
  have equal : Completion.context calls h i.ready = context i.ready :=
    ActionSource.current_context calls h i.ready locked rfl
  have closed : ClosedTextContext (Completion.context calls h i.ready) := by
    rw [equal]
    exact ⟨reached.closed_context.pure, reached.closed_context.noArguments, reached.closed_context.noNames⟩
  have model : ((ActionSource.blockMachine file calls h i.ready (env.functions.bodies (initialState row.info.stateSchema))).native
      ⟨file.prefixBytes, Completion.context calls h i.ready, h.catalog, {}⟩).model = Completion.context calls h i.ready :=
    congrArg (fun c : ParseContext => {c with scalarNames := (Completion.context calls h i.ready).scalarNames})
      (ClosedPhysical.nativeContext_model _ closed.noArguments)
  have block := blockClosed source.source.block.source
    (applicationBodySites (fun _ => rfl) model source.source.block.anchored) closed
  have disabled : (Completion.context calls h i.ready).procedureEffects = false := by rw [equal]; rfl
  rw [disabled] at block
  refine ⟨declarations, outputs, block.of_noEffects _, ?_⟩
  intro v selected
  have terminal := source.source.terminal
  rw [selected] at terminal
  cases terminal with
  | function kind returned =>
    have closedBody : ClosedTextContext (bodyContext h i.ready) :=
      ⟨reached.closed_body_context.pure, reached.closed_body_context.noArguments, reached.closed_body_context.noNames⟩
    exact returnClosed closedBody returned.original.returned

end Silver.ScalarFunctions.Occurrence.Mixed.Executable

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed
open ExpressionFunctions ExpressionFunctions.PackageNative Executable
open ApplicationPackageDeclarations ApplicationPackageBodies
open ProtectedObjects

/-- All source readings at every retained completion cursor are closed.
The action quantifier follows the original private-entry history, and the
ordinary quantifiers follow this reading's actual suffix. Neither depends
on a call being reached from Main or on process arguments being valid. -/
structure Reading.PackageCalleeBounds {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : Prop where
  expressions :
    let file := OriginalFile.packed sources .packageBody
    ∀ row ∈ reading.program.sourceSuffix.rows,
      let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
      selected file.prefixBytes h → ∀ p (valid : ValidText file.prefixBytes)
        (frame : ReaderFrame file.prefixBytes h.frame) (body : CheckedBody) start close,
      BodyAt (h.sourceReaders file p valid frame) (callerAt h.context) h.frame.position body start close →
      ClosedInput body.result.originalInput.value
  ordinary :
    let file := OriginalFile.packed sources .packageBody
    ∀ row ∈ reading.program.sourceSuffix.rows, ∀ (i : OrdinaryRuntime.Installation) env,
      i.Original ctx.physical.toPhysicalWorkers file
        (PackageReaders.completionCalls file (bodyLength reading.represented)
          ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
        (ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
          ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
        row.before.globals row.before.info (sources.prefix .packageSpecification) reading.program.specification
        reading.original.inventory.specified.seeds env row.result → ClosedPackageCode i.code
  actions :
    let file := OriginalFile.packed sources .packageBody
    let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
    ∀ saved inner rows ended,
      BodyFrame.Entry file.prefixBytes reading.program.actionOuter.globals reading.program.actionOuter.info saved inner →
      BodyFrame.Completions (Completion.step (MainPhysical.expression file) calls) file.prefixBytes inner saved rows ended →
      ended.globals.position ≠ 0 → ∀ row ∈ rows, ∀ (i : ActionRuntime.Installation) env,
      i.Original file calls
        (ControlNative.PackageBody.ordinaryCalls file (bodyLength reading.represented)
          ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
        row (sources.prefix .packageSpecification) reading.program.specification
        reading.original.inventory.specified.seeds env → ClosedPackageCode i.code

theorem Reading.packageCalleeBounds {ctx : Context} {sources : ApplicationUnits.Bundle}
    (reading : Reading ctx sources) : reading.PackageCalleeBounds := by
  let file := OriginalFile.packed sources .packageBody
  let calls := PackageReaders.completionCalls file (bodyLength reading.represented)
    ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary
  have size := specification_prefix_valid sources reading.valid .packageBody
  have sourcesAt := reading.program.suffix_sources reading.valid
  have headers := OrdinarySource.current_routine_headers
    (base := PackageReaders.unitCalls file (bodyLength reading.represented)
      ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
    (expression := MainPhysical.expression file) (calls := calls)
    reading.program.sourceSuffix.completions (fun row member => (sourcesAt.2 row member).1)
  constructor
  · dsimp only
    intro row member chosen p valid frame body start close atBody
    let h := ExpressionFunctions.packageHeader file.prefixBytes row.before.globals row.before.info
    have present := OrdinarySource.current_routine_positive
      (base := PackageReaders.unitCalls file (bodyLength reading.represented)
        ctx.booleans.condition ctx.imports.cells ctx.imports.ordinary)
      (expression := MainPhysical.expression file) (calls := calls)
      reading.program.sourceSuffix.completions row member
    obtain ⟨room, signed, framed, positive, _⟩ := Completion.accepted_arm present
    have eligible : h.Eligible file.prefixBytes row.before.info := ⟨room, signed, framed, positive, chosen⟩
    have closed := packageHeader_closed (file := file) (sourcesAt.2 row member).1.frame.tables eligible
    have cursor : start ≤ file.prefixBytes.length + 1 :=
      atBody.opening.2.2.2 ▸ Nat.succ_le_succ atBody.opening.2.1
    exact expressionResultClosed ⟨closed.pure, closed.noArguments, closed.noNames⟩ cursor atBody.operand
  · dsimp only
    intro row member i env source
    exact currentInstallationClosed (file := file) size (sourcesAt.2 row member).1 (headers row member)
      (sourcesAt.2 row member).2.2 source
  · dsimp only
    intro saved inner rows ended entry history live row member i env source
    have original := reading.program.action_row_sources reading.valid entry history live row member
    have zero : saved.completed = 0 := entry.name ▸ entry.empty
    obtain ⟨inside, selected, progress, _⟩ := (history.accepted live (by omega)).2.2 row member
    have operation := Completion.operation_of_row inside selected progress
    have header := ActionSource.operation_header_source operation original.frame
    have starts := ActionRuntime.completion_starts history (reading.program.action_entry_first reading.valid entry)
    exact currentActionClosed (file := file) size original header (starts row member) source

end Silver.ScalarFunctions.Initializers.MainPhysical.Application.CurrentTools
