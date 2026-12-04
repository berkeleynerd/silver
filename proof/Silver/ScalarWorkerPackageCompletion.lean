module

public import Silver.ScalarInitializerPackedExpressionSite
public import Silver.ScalarInitializerPackedObjectCalls
public import Silver.ScalarInitializerPackedRoutineWorkers
public import Silver.ScalarWorkerApplicationScanner
public import Silver.ScalarWorkerStaticBounds

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ConditionNative ConditionNative.Reached ControlNative.PackageBody
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackages ArrayBindings.InitializerCells

/-- The original local object reads the array backing of the hidden frame.
Every choice of machine-representable inactive slots is allowed. -/
abbrev ObjectStorage := ParserState → { raw : Storage // ArrayBindings.Native.StorageType raw }

/-- Package_Object_At omits the array-table argument of Scalar_Constraint_At
in both its global and local mode. -/
def constraint (workers : PhysicalWorkers) (text : Source) (p : Nat)
    (names : ScalarExpression.Environment) (base : Integer.Interval) : ScalarConstraintResult :=
  StaticHeaders.constraint workers text p names base {}

theorem constraint_eq (lib : PhysicalLibrary) {text p names base} (size : ValidText text)
    (valid : ScalarExpression.ValidEnvironment text names) :
    constraint lib.toPhysicalWorkers text p names base = scalarConstraintAt text p names base :=
  StaticHeaders.constraint_eq lib size valid (ArrayBindings.ValidTable.emptyItems (ArrayBindings.valid_empty_types text))

def objectCalls (workers : PhysicalWorkers) (reader : BooleanElaboration.Native.Reader)
    (storage : ObjectStorage) : PackageObjectNative.Calls where
  base := {modelObjectCalls reader with constraint := constraint workers}
  integer text state pos first last catalog :=
    let ctx := initializerContext state first last
    let args : Workers.Inputs := ⟨text, ctx, (storage state).val, catalog, {mask := ⟨ctx.maskFirst, ctx.maskAfter⟩}⟩
    workers.integerAt args (booleanDeclarationFacts state) pos
  boolean text state pos first last catalog :=
    let ctx := initializerContext state first last
    let args : Workers.Inputs := ⟨text, ctx, (storage state).val, catalog, NativeInput.ordinary⟩
    let f := booleanDeclarationFacts state
    let result := workers.out.read .condition args pos f f.count
    (result.value, result.reads)

theorem object_cursor {calls : PackageObjectNative.Calls} (take : calls.base.take = tokenAfter)
    (text : Source) (state info localObject catalog) :
    (PackageObjectNative.run calls text state info localObject catalog).object.frame.position ≤ text.length + 1 := by
  by_cases failed : (PackageObjectNative.run calls text state info localObject catalog).object.frame.position = 0
  · rw [failed]
    exact Nat.zero_le _
  obtain ⟨named, typed, value, name, kind, parsed, done, _⟩ := PackageObjectNative.source failed
  have a := congrArg PackageObjectNative.Frame.text (PackageObjectNative.name_header name)
  have b := congrArg PackageObjectNative.Frame.text (PackageObjectNative.type_header kind)
  change named.text = text at a
  change typed.text = named.text at b
  have c : value.text = typed.text := by
    split at parsed
    · have eq := congrArg PackageObjectNative.Frame.text (PackageObjectNative.scalar_header parsed)
      exact eq
    · have eq := congrArg PackageObjectNative.Frame.text (PackageObjectNative.boolean_header parsed)
      exact eq
  have bounded := (PackageObjectNative.finish_window take (done ▸ failed)).2.1
  rwa [c, b, a, done] at bounded

def object (workers : PhysicalWorkers) (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (storage : ObjectStorage)
    (state : ParserState) (info : PackageBindings.Metadata) (localObject : Bool)
    (catalog : Visibility.Catalog) : NativeObject :=
  let calls := objectCalls workers reader storage
  let result := PackageObjectNative.run calls file.prefixBytes state info localObject catalog
  ⟨result.object, result.reads, Nat.le_trans (object_cursor (calls := calls) rfl _ _ _ _ _) (Nat.add_le_add_right length 1)⟩

def expression (workers : PhysicalWorkers) (file : OriginalFile) : RunExpression :=
  fun text ctx pos mark catalog =>
    let args : Workers.Inputs := ⟨text, ClosedPhysical.nativeContext ctx, ofList [], catalog, NativeInput.ordinary⟩
    let f := ActiveFlow.initial ctx.scalarNames (Predicate.initialFacts ctx.hasArguments)
    NativeBody.implementation.eval text (workers.inputCalls (CatalogOperands.fileAt file text) args f) mark
      (fixedAfter text pos "(" false)

def inputReader (workers : PhysicalWorkers) (file : OriginalFile) (text : Source) (ctx : ParseContext)
    (p : Nat) (facts : ActiveFlow) (catalog : Visibility.Catalog) (formal : FunctionBindings.Formal)
    (policy : NativeInput.Policy) (initials : ArrayBindings.Initials) : NativeInput.Result :=
  let args : Workers.Inputs := ⟨text, ClosedPhysical.nativeContext ctx, ofList (initials.map Integer.Interval.singleton), catalog, policy⟩
  NativeInput.implementation.eval (workers.inputCalls (CatalogOperands.fileAt file text) args facts) formal p

noncomputable def body (workers : PhysicalWorkers) (invocation : OriginalFile) (text : Source) (ctx : ParseContext)
    (before : ApplicationScan) (stop : BodyStop) (required : Bool) (catalog : Visibility.Catalog)
    (procedures : ProcedureBindings.Metadata) : ApplicationScan :=
  let file := CatalogOperands.fileAt invocation text
  let machine := ControlNative.PackageBody.machine file ctx catalog (fun cat => CatalogDeclarations.lookup cat ctx.arrayTypes)
  ApplicationScanReader.read workers machine ⟨.tail stop required, ⟨text, ctx, catalog, procedures⟩, before⟩

def returned (workers : PhysicalWorkers) (file : OriginalFile) : RunReturn :=
  fun text ctx scan mark catalog =>
    let args : Workers.Inputs := ⟨text, ClosedPhysical.nativeContext ctx, ofList [], catalog, NativeInput.ordinary⟩
    RoutineReturn.implementation.eval (workers.inputCalls (CatalogOperands.fileAt file text) args scan.facts) mark
      (fixedAfter text scan.position "return" true)

noncomputable def ordinary (workers : PhysicalWorkers) (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : Storage) (storage : ObjectStorage)
    (base : OrdinaryCalls) : OrdinaryCalls :=
  {ordinaryCalls file length reader cells base with
    object := fun _ => object workers file length reader storage
    input := inputReader workers file
    tail := body workers file
    returned := returned workers file}

/-- Each invocation runs the original completion prefix, expression/ordinary
choice and final metadata installation with its physical readers. -/
noncomputable def completion (workers : PhysicalWorkers) (file : OriginalFile) (length : file.prefixBytes.length ≤ maxSourceLength)
    (reader : BooleanElaboration.Native.Reader) (cells : Storage) (storage : ObjectStorage)
    (base : OrdinaryCalls) :=
  PackageNative.run (expression workers file) (ordinary workers file length reader cells storage base)

private theorem object_equal {file : OriginalFile} (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (cells : Storage) (storage : ObjectStorage) (length : file.prefixBytes.length ≤ maxSourceLength)
    (h : PackageHeader) {info state} (valid : file.Valid) (size : ValidText file.prefixBytes)
    (fields : ObjectFields file.prefixBytes info state) (started : file.first ≤ state.position)
    (within : h.catalog.library.completed ≤ h.catalog.library.routines.length)
    (typed : h.catalog.library.Typed) (writes : CompletedFunctionWrites h.catalog.library) :
    object lib.toPhysicalWorkers file length reader storage state info true h.catalog =
      PackagePhysical.nativeObject file length reader cells state info true h.catalog := by
  let exec := objectCalls lib.toPhysicalWorkers reader storage
  let model := PackagePhysical.calls file reader cells
  let s := PackageObjectNative.initial model file.prefixBytes state info true h.catalog
  have equal : PackageObjectNative.run exec file.prefixBytes state info true h.catalog =
      PackageObjectNative.run model file.prefixBytes state info true h.catalog := by
    simp only [PackageObjectNative.run, PackageObjectNative.implementation, PackageObjectNative.Tree.eval]
    change ((PackageObjectNative.nameStep model s).map _).getD _ = ((PackageObjectNative.nameStep model s).map _).getD _
    cases name : PackageObjectNative.nameStep model s with
    | none => rfl
    | some named =>
      simp only [Option.map_some, Option.getD_some]
      change ((PackageObjectNative.typeStep exec named).map _).getD _ =
        ((PackageObjectNative.typeStep model named).map _).getD _
      have hidden := PackageObjectNative.name_local_frame rfl name
      have present := hidden.2.2.2
      rw [hidden.2.2.1] at present
      have framed : ReaderFrame file.prefixBytes named.result.object.frame := by
        rw [hidden.2.2.1]
        exact fields.reader.hide_outer _ _ present
      have textEq : named.text = file.prefixBytes := congrArg PackageObjectNative.Frame.text (PackageObjectNative.name_header name)
      let mark := model.base.typeAt named.text named.result.object.frame named.info
        (if named.constantEnd = 0 then named.colonEnd else named.constantEnd)
      have sameConstraint : constraint lib.toPhysicalWorkers named.text mark.after named.result.object.frame.scalarNames mark.bounds =
          model.base.constraint named.text mark.after named.result.object.frame.scalarNames mark.bounds := by
        rw [textEq]
        exact constraint_eq lib size framed.native.base.2.2.2.2.2.1
      have typeEq : PackageObjectNative.typeStep exec named = PackageObjectNative.typeStep model named :=
        congrArg (fun result => PackageObjectNative.typeStep {model with
          base := {model.base with constraint := fun _ _ _ _ => result}} named) sameConstraint
      rw [typeEq]
      cases kind : PackageObjectNative.typeStep model named with
      | none => rfl
      | some t =>
        simp only [Option.map_some, Option.getD_some]
        have header := PackageObjectNative.local_header reader rfl name kind
        let raw := storage t.result.object.frame
        have read := Application.packageLocalStage lib (h := h) valid size fields started within typed writes name kind raw.val raw.property
        have iv : PackageObjectNative.scalarValue exec t = PackageObjectNative.scalarValue model t := by
          simp only [PackageObjectNative.scalarValue, header.2.2.1, ↓reduceIte, header.1]
          exact read.1
        have bv : PackageObjectNative.booleanValue exec t = PackageObjectNative.booleanValue model t := by
          simp only [PackageObjectNative.booleanValue, header.2.2.1, ↓reduceIte, header.1]
          exact congrArg (fun v : ConditionResult × ScalarReadEffects.ReadEffect => (v.1.after, v.2.stateReads)) read.2
        have si : PackageObjectNative.scalarStep exec t = PackageObjectNative.scalarStep model t := by
          unfold PackageObjectNative.scalarStep
          rw [iv]
          rfl
        have bo : PackageObjectNative.booleanStep exec t = PackageObjectNative.booleanStep model t := by
          unfold PackageObjectNative.booleanStep
          rw [bv]
          rfl
        rw [si, bo]
        rfl
  have same {a b : NativeObject} (result : a.result = b.result) (reads : a.reads = b.reads) : a = b := by
    cases a
    cases b
    cases result
    cases reads
    rfl
  exact same (congrArg PackageObjectNative.Result.object equal) (congrArg PackageObjectNative.Result.reads equal)

attribute [local irreducible] object constraint

/-- These fields are available before a selected completion returns, including
when a later signature, body or package metadata test rejects the program. -/
structure Prefix (file : OriginalFile) (globals : ParserState) (info : PackageBindings.Metadata) : Prop where
  reader : ReaderFrame file.prefixBytes globals
  typed : info.Typed
  tables : Tables globals
  states : StateFrame info.states globals
  declarations : StateDeclarations file.prefixBytes info.states
  bounds : ∀ row ∈ info.states, row.declaredBounds.isEmpty = false
  first : file.first ≤ globals.position
  writes : CompletedFunctionWrites info

private structure LocalFrame (file : OriginalFile) (h : PackageHeader) (s : InitializationFrame) : Prop where
  objects : ObjectFields file.prefixBytes h.signature.info s.frame
  first : file.first ≤ s.frame.position
  earlier : ∀ row ∈ h.signature.info.states, row.name.first < s.frame.position

private structure Header (file : OriginalFile) (h : PackageHeader) : Prop where
  localFrame : LocalFrame file h {frame := h.frame}
  within : h.catalog.library.completed ≤ h.catalog.library.routines.length
  typed : h.catalog.library.Typed
  writes : CompletedFunctionWrites h.catalog.library

private theorem header {file : OriginalFile} {globals info} (size : ValidText file.prefixBytes)
    (prior : Prefix file globals info) (room : info.completed < info.routines.length)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position ≠ 0) :
    Header file (ExpressionFunctions.packageHeader file.prefixBytes globals info) := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have win : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have written : ApplicationPackageRoutineFrame.routineFrame routineFrameReaders file.prefixBytes globals
      h.signature.info h.index h.signature.header.position = h.frame := rfl
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have rows := routineFrame_source rfl rfl rfl (states ▸ prior.states) win written present
  obtain ⟨_, kept, added⟩ := routineFrame_tables (calls := routineFrameReaders) rfl rfl written present
  have position : h.frame.position = h.signature.header.position := added.position.trans kept.position
  have count := congrArg PackageBindings.Metadata.completed (readSignature_exec file.prefixBytes globals info true).retains_fields
  change h.signature.info.completed = info.completed at count
  have tables := readSignature_tables file.prefixBytes globals info
  refine ⟨⟨⟨packageHeader_frame size prior.reader prior.typed,
    routineFrame_closed (calls := routineFrameReaders) rfl rfl prior.tables present, rows.source.scalarFields⟩,
    position ▸ Nat.le_trans prior.first (Nat.le_of_lt order.progress), rows.source.statesBefore⟩, ?_,
    readSignature_completion_typed size globals prior.reader info prior.typed, ?_⟩
  · change h.signature.info.completed ≤ h.signature.info.routines.length
    rw [count, show h.signature.info.routines.length = info.routines.length from tables.lengths.2]
    exact Nat.le_of_lt room
  · apply prior.writes.of_prefix (Nat.le_of_eq count)
    intro i earlier
    exact (tables.otherRoutines i (by omega)).symm

private theorem local_context {file : OriginalFile} {h : PackageHeader} {s : InitializationFrame} (fr : LocalFrame file h s) :
    ClosedPhysical.nativeContext (context s) = ApplicationPackageCompletion.nativeContext s := by
  have first := fr.objects.closed.dynamicFirst
  have after : s.frame.dynamicAfter = 0 := by
    rcases fr.objects.reader.native.base.2.2.1 with absent | present
    · exact absent.2
    · exact False.elim ((Nat.ne_of_gt present.1) first)
  simp only [ClosedPhysical.nativeContext, context, procedurePrefixContext, Predicate.contextOf,
    ApplicationPackageCompletion.nativeContext, Adapter.contextOf, first, after]

private theorem locals_equal {file : OriginalFile} (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (length : file.prefixBytes.length ≤ maxSourceLength) (cells : Storage) (storage : ObjectStorage) (base : OrdinaryCalls)
    (valid : file.Valid) (size : ValidText file.prefixBytes) {h} (domain : Header file h)
    (s : InitializationFrame) (fr : LocalFrame file h s) :
    let c := ordinaryCalls file length reader cells base
    let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
    enteredLocals a file.prefixBytes h h.catalog s = enteredLocals c file.prefixBytes h h.catalog s ∧
      ∀ final, enteredLocals c file.prefixBytes h h.catalog s = some final →
        LocalFrame file h final ∧ fixedAfter file.prefixBytes final.frame.position "begin" true ≠ 0 := by
  let c := ordinaryCalls file length reader cells base
  let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
  let text := file.prefixBytes
  change enteredLocals a text h h.catalog s = enteredLocals c text h h.catalog s ∧
    ∀ final, enteredLocals c text h h.catalog s = some final →
      LocalFrame file h final ∧ fixedAfter text final.frame.position "begin" true ≠ 0
  rw [enteredLocals.eq_def a text h h.catalog s, enteredLocals.eq_def c text h h.catalog s]
  rw [show a.primitives = c.primitives from rfl]
  by_cases opening : c.primitives.takeToken text s.frame.position (.word "begin") ≠ 0
  · simp only [ite_eq_left opening]
    refine ⟨trivial, ?_⟩
    intro final eq
    cases eq
    exact ⟨fr, opening⟩
  · simp only [ite_eq_right opening]
    by_cases clash : (formalIndices h.item).any (fun i =>
        c.primitives.sameName text ⟨c.primitives.skipAt text s.frame.position,
          c.primitives.nameAfter text (c.primitives.skipAt text s.frame.position)⟩ (h.signature.info.parameterAt i).bodyName) = true
    · simp [clash]
    · simp only [ite_eq_right clash]
      let obj := c.object text s.frame h.signature.info true h.catalog
      let next : InitializationFrame := {s with
        frame := obj.result.frame
        reads := PackageBindings.stateUnion s.reads obj.reads}
      have same : a.object text s.frame h.signature.info true h.catalog = obj :=
        object_equal lib reader cells storage length h valid size fr.objects fr.first domain.within domain.typed domain.writes
      rw [same]
      change (if _ : s.frame.position < obj.result.frame.position then enteredLocals a text h h.catalog next else none) =
        (if _ : s.frame.position < obj.result.frame.position then enteredLocals c text h h.catalog next else none) ∧
        ∀ final, (if _ : s.frame.position < obj.result.frame.position then enteredLocals c text h h.catalog next else none) = some final →
          LocalFrame file h final ∧ fixedAfter text final.frame.position "begin" true ≠ 0
      by_cases advanced : s.frame.position < obj.result.frame.position
      · simp only [dite_eq_left advanced]
        have fields := local_object_domain (file := file) (reader := reader) (cells := cells) size fr.objects fr.earlier
          (Nat.ne_of_gt (Nat.zero_lt_of_lt advanced))
        exact locals_equal lib reader length cells storage base valid size domain next
          ⟨fields, Nat.le_trans fr.first (Nat.le_of_lt advanced), fun row mem => Nat.lt_trans (fr.earlier row mem) advanced⟩
      · simp [advanced]
termination_by maxSourceLength + 1 - s.frame.position
decreasing_by exact Nat.sub_lt_sub_left (Nat.lt_of_lt_of_le advanced obj.cursor) advanced

private theorem output_input {file : OriginalFile} (lib : PhysicalLibrary) (valid : file.Valid)
    (size : ValidText file.prefixBytes) {h s} (domain : Header file h) (fr : LocalFrame file h s)
    (formal : FunctionBindings.Formal) :
    let p := outputStart file.prefixBytes s
    let f := procedurePrefixFacts s.frame 0
    inputReader lib.toPhysicalWorkers file file.prefixBytes (context s) p f h.catalog formal NativeInput.ordinary [] =
      outputInput file file.prefixBytes (context s) p f h.catalog formal NativeInput.ordinary [] := by
  let text := file.prefixBytes
  let p := outputStart text s
  let f := procedurePrefixFacts s.frame 0
  have reads := Application.completionReaders lib h s valid size domain.localFrame.objects.reader fr.objects.reader
    domain.within domain.typed domain.writes f (ApplicationPackageCompletion.initial_flow_valid s fr.objects.reader)
  unfold inputReader outputInput
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, local_context fr]
  by_cases missing : p = 0
  · change NativeInput.implementation.eval _ formal p = NativeInput.implementation.eval _ formal p
    rw [missing]
    rfl
  · let first := skipAt text s.frame.position
    let last := nameAfter text first
    have pos : fixedAfter text last ":=" false ≠ 0 := missing
    have name := model_name_advances text first (model_fixed_input_nonzero text last ":=" false pos)
    have after := model_fixed_advances text last ":=" false (model_name_valid text first) (by decide) pos
    have start := skipAt_advances text s.frame.position fr.objects.reader.cursor (Nat.ne_of_gt name.1)
    have full := reads NativeInput.ordinary (.inl ⟨rfl,rfl⟩) True.intro p
      (Nat.le_trans fr.first (Nat.le_trans start (Nat.le_of_lt (Nat.lt_trans name.2 after))))
      (fixedAfter_result_bound _ _ ":=" false (by decide))
    exact full.2.2 formal

private theorem output_equal {file : OriginalFile} (lib : PhysicalLibrary) {reader cells length}
    (storage : ObjectStorage) (base : OrdinaryCalls) (valid : file.Valid) (size : ValidText file.prefixBytes)
    {h s} (domain : Header file h) (fr : LocalFrame file h s) (formal : PackageBindings.Formal) :
    let c := ordinaryCalls file length reader cells base
    let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
    outputState a file.prefixBytes h.catalog formal s = outputState c file.prefixBytes h.catalog formal s ∧
      ∀ out, outputState c file.prefixBytes h.catalog formal s = some out → LocalFrame file h out := by
  let c := ordinaryCalls file length reader cells base
  let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
  let text := file.prefixBytes
  let p := outputStart text s
  let f := procedurePrefixFacts s.frame 0
  let param : FunctionBindings.Formal := ⟨formal.bodyName.first, formal.bodyName.after, formal.kind, formal.bounds, 0⟩
  have same := output_input lib valid size domain fr param
  change a.input text (context s) p f h.catalog param NativeInput.ordinary [] =
    c.input text (context s) p f h.catalog param NativeInput.ordinary [] at same
  constructor
  · let observe (value : NativeInput.Result) : Option InitializationFrame :=
      if formal.mode ≠ .output then some s else
      if !c.primitives.validName text formal.bodyName then none else
      let first := c.primitives.skipAt text s.frame.position
      let last := c.primitives.nameAfter text first
      if !c.primitives.sameName text ⟨first, last⟩ formal.bodyName then none else
      let following := c.primitives.takeToken text value.after (.symbol ";")
      if following ≤ s.frame.position then none else
        some ⟨{s.frame with position := following}, PackageBindings.stateUnion s.reads value.reads.stateReads, true⟩
    exact congrArg observe same
  · intro out parsed
    dsimp only [outputState] at parsed
    split at parsed
    · cases parsed
      exact fr
    · split at parsed
      · contradiction
      · split at parsed
        · contradiction
        · split at parsed
          · contradiction
          · rename_i progress
            cases parsed
            have advances := Nat.lt_of_not_ge progress
            exact ⟨⟨fr.objects.reader.at_position (fixedAfter_result_bound _ _ ";" false (by decide)),
              ⟨⟨fr.objects.closed.dynamicFirst, fr.objects.closed.names, fr.objects.closed.arrayNames⟩, fr.objects.closed.pure⟩,
              fr.objects.fields⟩, Nat.le_trans fr.first (Nat.le_of_lt advances),
              fun row mem => Nat.lt_trans (fr.earlier row mem) advances⟩

attribute [local irreducible] outputState

private theorem outputs_equal {file : OriginalFile} (lib : PhysicalLibrary) {reader cells length}
    (storage : ObjectStorage) (base : OrdinaryCalls) (valid : file.Valid) (size : ValidText file.prefixBytes)
    {h s} (domain : Header file h) (fr : LocalFrame file h s) :
    let c := ordinaryCalls file length reader cells base
    let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
    installOutputs a file.prefixBytes h h.catalog s = installOutputs c file.prefixBytes h h.catalog s := by
  let c := ordinaryCalls file length reader cells base
  let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
  have fold (indices : List Nat) (state : InitializationFrame) (ready : LocalFrame file h state) :
      indices.foldlM (fun next i => outputState a file.prefixBytes h.catalog (h.signature.info.parameterAt i) next) state =
      indices.foldlM (fun next i => outputState c file.prefixBytes h.catalog (h.signature.info.parameterAt i) next) state := by
    induction indices generalizing state with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldlM_cons, Option.bind_eq_bind]
      have same := output_equal (reader := reader) (cells := cells) (length := length)
        lib storage base valid size domain ready (h.signature.info.parameterAt i)
      rw [same.1]
      cases parsedOutput : outputState c file.prefixBytes h.catalog (h.signature.info.parameterAt i) state with
      | none => rfl
      | some next => exact ih next (same.2 next parsedOutput)
  let finish (parsed : Option InitializationFrame) : Option InitializationFrame := do
    if h.item.count = 0 then some s else
      let initialized ← parsed
      let frame ← appendOutputs c.primitives file.prefixBytes h.signature.info (formalIndices h.item) initialized.frame
      some {initialized with frame}
  exact congrArg finish (fold (formalIndices h.item) s fr)

private theorem local_begun {file : OriginalFile} {length reader cells base h s}
    (fr : LocalFrame file h s) (opening : fixedAfter file.prefixBytes s.frame.position "begin" true ≠ 0) :
    LocalFrame file h (begun (ordinaryCalls file length reader cells base) file.prefixBytes s) := by
  have win := fixed_window (by decide : 0 < "begin".toList.length) opening
  exact ⟨⟨fr.objects.reader.at_position win.2, ⟨⟨fr.objects.closed.dynamicFirst, fr.objects.closed.names,
    fr.objects.closed.arrayNames⟩, fr.objects.closed.pure⟩, fr.objects.fields⟩,
    Nat.le_trans fr.first (Nat.le_of_lt win.1), fun row mem => Nat.lt_trans (fr.earlier row mem) win.1⟩

private theorem after_outputs {file : OriginalFile} {length reader cells base globals info locals ready}
    (size : ValidText file.prefixBytes) (prior : Prefix file globals info)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (hdom : Header file (ExpressionFunctions.packageHeader file.prefixBytes globals info))
    (fr : let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
      LocalFrame file h (begun (ordinaryCalls file length reader cells base) file.prefixBytes locals))
    (outputs : let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
      let c := ordinaryCalls file length reader cells base
      installOutputs c file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready)
    (checked : (ordinaryCalls file length reader cells base).primitives.validState file.prefixBytes ready.frame = true) :
    ControlNative.PackageBody.Frame file (ExpressionFunctions.packageHeader file.prefixBytes globals info) ready := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  let c := ordinaryCalls file length reader cells base
  have fields : FrameFields file h.signature.info (begun c file.prefixBytes locals).frame :=
    ⟨.of_reader size fr.objects.reader, fr.objects.closed, fr.first, fr.objects.fields, fr.earlier⟩
  have order := readSignature_completed_order file.prefixBytes globals info signed
  have win : HeaderWindow globals.position h.signature.header.position ((formalIndices h.item).map h.signature.info.parameterAt) :=
    HeaderWindow.of_offsets order.progress order.formals.span order.formals.before
  have states : h.signature.info.states = info.states := readSignature_states file.prefixBytes globals info true
  have apart : ∀ formal ∈ ApplicationPackageFormalStorage.chosen true h.signature.info (formalIndices h.item), ∀ row ∈ h.signature.info.states,
      formal.bodyName.first ≠ row.name.first := by
    intro formal member row declared
    have pos := (win.entries formal ((chosen_sublist true h.signature.info _).subset member)).1
    exact Nat.ne_of_gt (Nat.lt_of_lt_of_le (prior.states.statesBefore row (states ▸ declared)) pos)
  have installed := install_outputs reader c.primitives (c := c) rfl fields hdom.typed apart outputs
  exact installed.checked checked hdom.typed (states ▸ prior.declarations) (states ▸ prior.bounds)

private theorem scan_and_return {file : OriginalFile} (lib : PhysicalLibrary) {h s}
    (valid : file.Valid) (size : ValidText file.prefixBytes) (dom : Header file h)
    (reached : ControlNative.PackageBody.Frame file h s) :
    let stop := if h.item.kind = .function then BodyStop.returnOnly else .endOnly
    let required := decide (h.item.kind = .procedure) && !s.initialized
    let out := scanned file h s
    body lib.toPhysicalWorkers file file.prefixBytes (context s) (input h s) stop required h.catalog {} = out ∧
      (out.scan.position ≠ 0 → returned lib.toPhysicalWorkers file file.prefixBytes (context s) out.scan (mark h) h.catalog =
        ClosedPhysical.returned file file.prefixBytes (context s) out.scan (mark h) h.catalog) := by
  let root := ApplicationPackageCompletion.nativeContext s
  let sc := scope file h s
  let tables := fun cat => CatalogDeclarations.lookup cat (context s).arrayTypes
  let m := ControlNative.PackageBody.machine file (context s) h.catalog tables
  let stop := if h.item.kind = .function then BodyStop.returnOnly else .endOnly
  let required := decide (h.item.kind = .procedure) && !s.initialized
  let site : ControlNative.Application.Invocation := ⟨.tail stop required, sc, input h s⟩
  let out := ControlNative.Application.scan m site
  have rootEq : m.root = root := Application.packageNativeContext reached
  have ctxEq : m.native sc = root := rootEq
  have sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ s.frame.names, name.staticLength ≤ maxSourceLength
    rw [reached.closed.names]
    exact fun _ member => False.elim (List.not_mem_nil member)
  have native : FunctionDeclarationNative.NativeValidState file.prefixBytes s.frame :=
    ⟨reached.valid, reached.scalars, reached.closed.names ▸ namesBoundsValid_empty⟩
  have contextValid := FunctionDeclarationNative.body_context_valid file.prefixBytes s.frame 0 native (Nat.zero_le _)
  have workers := Application.packedBodyWorkerFamily lib (file := file) root h.catalog valid size rfl sizes
    (FunctionBindings.valid_empty _) dom.localFrame.objects.reader.native.base.2.2.2.2.2.2.2.1 dom.within dom.typed
    (RoutineCatalogNative.header_formals_typed h dom.typed) dom.writes (bodies := tables h.catalog) (fun _ => rfl)
  have entry : ControlNative.Application.PhysicalEntry lib.toPhysicalWorkers m sc (input h s) :=
    ⟨reached.family tables, reached.entry valid tables, reached.prior, rootEq ▸ workers,
      ctxEq ▸ contextValid, ctxEq ▸ (FunctionDeclarationNative.body_initial_valid _ _ 0 native).2.2⟩
  have observed : scanned file h s = out := by
    unfold scanned tail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    rfl
  rw [observed]
  constructor
  · unfold body
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact ApplicationScanReader.read_equal lib m site (fun _ => rfl) entry
  · intro live
    have scannedFrame := (ControlNative.Application.scan_result m site m.layout entry.place entry.entry entry.states live).1.entry
    have result := ControlNative.Application.scan_workers lib m site (fun _ => rfl) entry live
    have flow : Predicate.Native.ValidFlow root out.scan.facts := ctxEq ▸ result.1
    have reads := Application.completionContextReaders lib h root valid size dom.localFrame.objects.reader contextValid
      rfl sizes dom.within dom.typed dom.writes out.scan.facts flow
    let p := fixedAfter file.prefixBytes out.scan.position "return" true
    unfold returned ClosedPhysical.returned
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, Application.packageNativeContext reached]
    unfold RoutineReturn.native
    by_cases absent : p = 0
    · simp only [RoutineReturn.implementation, RoutineReturn.Tree.eval,
        show fixedAfter file.prefixBytes out.scan.position "return" true = 0 from absent, ↓reduceIte]
    · have advanced := model_fixed_advances file.prefixBytes out.scan.position "return" true scannedFrame.bounded (by decide) absent
      have read := reads NativeInput.ordinary (.inl ⟨rfl, rfl⟩) True.intro p
        (Nat.le_trans scannedFrame.started (Nat.le_of_lt advanced)) (fixedAfter_result_bound _ _ _ _ (by decide))
      simp only [RoutineReturn.implementation, RoutineReturn.Tree.eval,
        show fixedAfter file.prefixBytes out.scan.position "return" true ≠ 0 from absent, ↓reduceIte]
      exact read.2.2 (RoutineReturn.formal (mark h))

private theorem ordinary_equal {file : OriginalFile} (lib : PhysicalLibrary) {length reader cells}
    (storage : ObjectStorage) (base : OrdinaryCalls) {globals info} (valid : file.Valid)
    (size : ValidText file.prefixBytes) (prior : Prefix file globals info)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (dom : Header file (ExpressionFunctions.packageHeader file.prefixBytes globals info)) :
    let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
    let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
    let c := ordinaryCalls file length reader cells base
    ordinaryBody a file.prefixBytes globals h h.catalog = ordinaryBody c file.prefixBytes globals h h.catalog := by
  let text := file.prefixBytes
  let h := ExpressionFunctions.packageHeader text globals info
  let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
  let c := ordinaryCalls file length reader cells base
  have localRead := locals_equal lib reader length cells storage base valid size dom _ dom.localFrame
  change ordinaryBody a text globals h h.catalog = ordinaryBody c text globals h h.catalog
  simp only [ordinaryBody, ordinaryTree, OrdinaryTree.eval]
  rw [localRead.1]
  cases decls : enteredLocals c text h h.catalog {frame := h.frame} with
  | none => rfl
  | some locals =>
    simp only [Option.bind_some]
    obtain ⟨fr, began⟩ := localRead.2 locals decls
    have started := local_begun (length := length) (reader := reader) (cells := cells) (base := base) fr began
    rw [show begun a text locals = begun c text locals from rfl, outputs_equal lib storage base valid size dom started]
    cases outputs : installOutputs c text h h.catalog (begun c text locals) with
    | none => rfl
    | some ready =>
      simp only [Option.bind_some]
      rw [show a.primitives = c.primitives from rfl]
      by_cases checked : c.primitives.validState text ready.frame = true
      · simp only [checked, ↓reduceIte, Option.bind_eq_bind]
        have reached := after_outputs size prior signed dom started outputs checked
        have same := scan_and_return lib valid size dom reached
        have scanner : bodyScan a text h h.catalog ready = bodyScan c text h h.catalog ready := same.1
        rw [scanner]
        let out := bodyScan c text h h.catalog ready
        have ret : checkedReturn a text h.catalog h (completionContextOf c.primitives ready) out =
            checkedReturn c text h.catalog h (completionContextOf c.primitives ready) out := by
          unfold checkedReturn
          by_cases failed : out.scan.position = 0
          · simp only [failed, ↓reduceIte]
          · simp only [failed, ↓reduceIte]
            rw [show a.returned text (completionContextOf c.primitives ready) out.scan (mark h) h.catalog =
              c.returned text (completionContextOf c.primitives ready) out.scan (mark h) h.catalog from same.2 failed]
            rfl
        rw [ret]
        rfl
      · rw [ite_eq_right checked, ite_eq_right checked]

/-- Compare the full physical completion result on the prefix the unit has
reached. A failure after the signature keeps its partially written Info. -/
theorem equal {file : OriginalFile} (r : Application.PackedReaders) {length reader cells}
    (storage : ObjectStorage) (base : OrdinaryCalls) {globals info} (valid : file.Valid)
    (size : ValidText file.prefixBytes) (prior : Prefix file globals info) :
    completion r.physical.toPhysicalWorkers file length reader cells storage base file.prefixBytes globals info =
      PackageNative.run (MainPhysical.expression file) (ordinaryCalls file length reader cells base) file.prefixBytes globals info := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  unfold completion
  rw [run_dispatch (expression r.physical.toPhysicalWorkers file) _,
    run_dispatch (MainPhysical.expression file) _]
  unfold dispatch
  by_cases full : info.completed ≥ info.routines.length
  · simp only [full, ↓reduceIte]
  · simp only [full, ↓reduceIte]
    by_cases noSignature : h.signature.header.position = 0
    · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.header.position = 0 from noSignature, ↓reduceIte]
    · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.header.position ≠ 0 from noSignature, ↓reduceIte]
      by_cases rejected : formalRangeRejected h.signature.info h.item = true
      · simp only [show formalRangeRejected (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.info
            (ExpressionFunctions.packageHeader file.prefixBytes globals info).item = true from rejected, ↓reduceIte]
      · simp only [show formalRangeRejected (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.info
            (ExpressionFunctions.packageHeader file.prefixBytes globals info).item = false from Bool.eq_false_iff.mpr rejected,
            Bool.false_eq_true, ↓reduceIte]
        by_cases missing : h.frame.position = 0
        · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position = 0 from missing, ↓reduceIte]
        · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position ≠ 0 from missing, ↓reduceIte]
          have dom := header size prior (Nat.lt_of_not_ge full) noSignature missing
          by_cases chosen : selected file.prefixBytes h
          · simp only [show selected file.prefixBytes (ExpressionFunctions.packageHeader file.prefixBytes globals info) from chosen, ↓reduceIte]
            have native : ClosedPhysical.nativeContext h.context = (expressionInputs file h).context := local_context dom.localFrame
            have value : expression r.physical.toPhysicalWorkers file file.prefixBytes h.context h.frame.position (mark h) h.catalog =
                MainPhysical.expression file file.prefixBytes h.context h.frame.position (mark h) h.catalog := by
              unfold expression
              rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, native]
              exact physicalExpression r h valid size dom.localFrame.objects.reader dom.localFrame.first dom.within dom.typed dom.writes
            exact congrArg (fun result => complete h globals (PackageNative.expressionResult globals result)) value
          · simp only [show ¬selected file.prefixBytes (ExpressionFunctions.packageHeader file.prefixBytes globals info) from chosen, ↓reduceIte]
            exact congrArg (complete h globals) (ordinary_equal r.physical storage base valid size prior noSignature dom)

/-- A completed source row retains all earlier routine effects and installs
the new function's empty write mask before the next routine is visible. -/
private theorem next_writes {text globals info expression calls}
    (prior : CompletedFunctionWrites info) (live : (run expression calls text globals info).globals.position ≠ 0) :
    CompletedFunctionWrites (run expression calls text globals info).info := by
  let h := ExpressionFunctions.packageHeader text globals info
  obtain ⟨room, _, _, _, arm, parsed, installed⟩ := accepted_arm live
  have tables := (accepted_tables live).2.2.2.1
  rw [installed] at tables ⊢
  have count : (arm.install h globals).info.completed = info.completed + 1 := rfl
  have inTable : info.completed < h.signature.info.routines.length := by
    rw [show h.signature.info.routines.length = info.routines.length from (readSignature_tables text globals info).lengths.2]
    exact room
  let updated := {h.item with bodyAfter := arm.following, mayRead := arm.reads, mayWrite := arm.writes, assigned := arm.assigned}
  have newRow : (arm.install h globals).info.routineAt (info.completed + 1) = updated := by
    change (h.signature.info.routines.set (info.completed + 1 - 1) updated).getD (info.completed + 1 - 1) {} = updated
    simp only [Nat.add_one_sub_one, List.getD_eq_getElem?_getD, List.getElem?_set_self inTable, Option.getD_some]
  intro i positive within fn
  change i ≤ (arm.install h globals).info.completed at within
  rw [count] at within
  by_cases newest : i = info.completed + 1
  · rw [newest, newRow] at fn ⊢
    exact (arm_progress parsed).2 fn
  · have earlier : i ≤ info.completed := by omega
    have same : (arm.install h globals).info.routineAt i = info.routineAt i := by
      simpa only [PackageBindings.Metadata.routineAt, List.getD_eq_getElem?_getD] using
        congrArg (fun item : Option PackageBindings.Routine => item.getD {}) (tables.otherRoutines (i - 1) (by omega))
    rw [same] at fn ⊢
    exact prior i positive earlier fn

theorem advance {file : OriginalFile} (r : Application.PackedReaders) {length reader cells}
    (storage : ObjectStorage) (base : OrdinaryCalls) {globals info} (valid : file.Valid)
    (size : ValidText file.prefixBytes) (prior : Prefix file globals info)
    (progress : let c := ordinaryCalls file length reader cells base
      globals.position < (run (MainPhysical.expression file) c file.prefixBytes globals info).globals.position) :
    let c := ordinaryCalls file length reader cells base
    let out := run (MainPhysical.expression file) c file.prefixBytes globals info
    Prefix file out.globals out.info := by
  let text := file.prefixBytes
  let h := ExpressionFunctions.packageHeader text globals info
  let c := ordinaryCalls file length reader cells base
  let out := run (MainPhysical.expression file) c text globals info
  have live : out.globals.position ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt progress)
  have domain : ReaderFrame text out.globals ∧ out.info.Typed := by
    by_cases chosen : selected text h
    · exact expression_installed_domain size prior.reader prior.typed c chosen live
    · obtain ⟨room, signed, _, present, _⟩ := accepted_arm live
      have dom := header size prior room signed present
      obtain ⟨arm, locals, s, ret, decls, outputs, checked, returned, ending, installed⟩ := ordinary_completion chosen live
      obtain ⟨fr, opening⟩ := (locals_equal r.physical reader length cells storage base valid size dom _ dom.localFrame).2 locals decls
      have begunFr := local_begun (reader := reader) (cells := cells) (length := length) (base := base) fr opening
      have frame := after_outputs size prior signed dom begunFr outputs checked
      obtain ⟨typed, _, bound⟩ := ordinary_installed_domain valid size prior.reader room frame decls outputs returned ending
      rw [show out = arm.install h globals from installed]
      exact ⟨prior.reader.at_position bound, typed⟩
  have stateEq : out.info.states = info.states := (accepted_tables live).2.2.1
  have writes : CompletedFunctionWrites out.info := next_writes prior.writes live
  change globals.position < out.globals.position at progress
  obtain ⟨_, _, _, _, arm, _, installed⟩ := accepted_arm live
  change Prefix file out.globals out.info
  rw [show out = arm.install h globals from installed] at domain stateEq progress writes ⊢
  refine ⟨domain.1, domain.2, ⟨prior.tables.dynamicFirst, prior.tables.names, prior.tables.arrayNames⟩,
    ?_, stateEq ▸ prior.declarations, stateEq ▸ prior.bounds, Nat.le_trans prior.first (Nat.le_of_lt progress), writes⟩
  rw [stateEq]
  exact ⟨ApplicationPackageExportRows.reframe prior.states.order rfl rfl (Nat.le_of_lt progress),
    fun row member => Nat.lt_trans (prior.states.statesBefore row member) progress, prior.states.scalarFields⟩

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion
end
