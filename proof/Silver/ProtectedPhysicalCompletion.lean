module

public import Silver.ProtectedPhysicalUnitDomains
public import Silver.ScalarInitializerPackedExpressionSite
public import Silver.ScalarInitializerPackedObjectCalls
public import Silver.ScalarInitializerPackedRoutineWorkers
public import Silver.ScalarWorkerPackageCompletionReader
public import Silver.ScalarWorkerPackedBodyFamily
public import Silver.ScalarWorkerApplicationFullScanner
public import Silver.ProtectedGetterPhysical

@[expose] public section
noncomputable section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions PackageNative
open ConditionNative ConditionNative.Reached ControlNative.PackageBody
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineSources
open ApplicationPackageRoutineClosedFrames ApplicationPackageObjectRows ApplicationPackageFrameLayout
open ApplicationPackageFormalStorage ApplicationPackages ArrayBindings.InitializerCells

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
        have bf : PackageObjectNative.booleanFields exec t = PackageObjectNative.booleanFields model t := by
          simp only [PackageObjectNative.booleanFields, header.2.2.1, ↓reduceIte, header.1]
          exact congrArg (fun v : ConditionResult × ScalarReadEffects.ReadEffect =>
            (v.1.after, v.2.stateReads, PackageBindings.unionCallees t.original.directCallees v.2.directCallees)) read.2
        have bv : PackageObjectNative.booleanValue exec t = PackageObjectNative.booleanValue model t :=
          congrArg (fun v => (v.1, v.2.1)) bf
        have si : PackageObjectNative.scalarStep exec t = PackageObjectNative.scalarStep model t := by
          unfold PackageObjectNative.scalarStep
          rw [iv]
          rfl
        have bo : PackageObjectNative.booleanStep exec t = PackageObjectNative.booleanStep model t := by
          unfold PackageObjectNative.booleanStep
          rw [bv, bf]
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
  PackageBindings.stateUnion PackageBindings.unionCallees

private theorem local_context {file : OriginalFile} {h : PackageHeader} {s : InitializationFrame} (fr : LocalFrame file h s) :
    ClosedPhysical.nativeContext (context s) = ApplicationPackageCompletion.nativeContext s := by
  have first := fr.objects.closed.dynamicFirst
  have after : s.frame.dynamicAfter = 0 := by
    rcases fr.objects.reader.native.base.2.2.1 with absent | present
    · exact absent.2
    · exact False.elim ((Nat.ne_of_gt present.1) first)
  simp only [ClosedPhysical.nativeContext, context, procedurePrefixContext, Predicate.contextOf, Predicate.contextFor,
    ApplicationPackageCompletion.nativeContext, Adapter.contextFor, first, after]

theorem locals_equal {file : OriginalFile} (lib : PhysicalLibrary) (reader : BooleanElaboration.Native.Reader)
    (length : file.prefixBytes.length ≤ maxSourceLength) (cells : Storage) (storage : ObjectStorage) (base : OrdinaryCalls)
    (valid : file.Valid) (size : ValidText file.prefixBytes) {h} (domain : Header file h)
    (s : InitializationFrame) (fr : LocalFrame file h s) :
    let c := Packages.ProtectedObjects.PackageReaders.ordinary file length reader cells base
    let a := ordinary lib.toPhysicalWorkers file length reader cells storage base
    enteredLocals a file.prefixBytes h h.catalog s = enteredLocals c file.prefixBytes h h.catalog s ∧
      ∀ final, enteredLocals c file.prefixBytes h h.catalog s = some final →
        LocalFrame file h final ∧ fixedAfter file.prefixBytes final.frame.position "begin" true ≠ 0 := by
  let c := Packages.ProtectedObjects.PackageReaders.ordinary file length reader cells base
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

private theorem input_equal {file : OriginalFile} (lib : PhysicalLibrary) (valid : file.Valid)
    (size : ValidText file.prefixBytes) {h s} (domain : Header file h) (fr : LocalFrame file h s)
    (p : Nat) (first : file.first ≤ p) (bound : p ≤ file.prefixBytes.length + 1)
    (formal : FunctionBindings.Formal) :
    inputReader lib.toPhysicalWorkers file file.prefixBytes (context s) p
        (procedurePrefixFacts s.frame 0) h.catalog formal NativeInput.ordinary [] =
      outputInput file file.prefixBytes (context s) p
        (procedurePrefixFacts s.frame 0) h.catalog formal NativeInput.ordinary [] := by
  have reads := Application.completionReaders lib h s valid size domain.localFrame.objects.reader fr.objects.reader
    domain.within domain.typed domain.writes _ (Application.completionPrefixFlow s fr.objects.reader)
  unfold inputReader outputInput
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, local_context fr]
  exact (reads NativeInput.ordinary (.inl ⟨rfl, rfl⟩) True.intro p first bound).2.2 formal

private theorem output_window {file : OriginalFile} {h s} (fr : LocalFrame file h s)
    (present : outputStart file.prefixBytes s ≠ 0) :
    file.first ≤ outputStart file.prefixBytes s ∧ outputStart file.prefixBytes s ≤ file.prefixBytes.length + 1 := by
  let text := file.prefixBytes
  let first := skipAt text s.frame.position
  let last := nameAfter text first
  have pos : fixedAfter text last ":=" false ≠ 0 := present
  have name := model_name_advances text first (model_fixed_input_nonzero text last ":=" false pos)
  have after := model_fixed_advances text last ":=" false (model_name_valid text first) (by decide) pos
  have start := skipAt_advances text s.frame.position fr.objects.reader.cursor (Nat.ne_of_gt name.1)
  exact ⟨Nat.le_trans fr.first (Nat.le_trans start (Nat.le_of_lt (Nat.lt_trans name.2 after))),
    fixedAfter_result_bound text last ":=" false (by decide)⟩

private theorem output_input {file : OriginalFile} (lib : PhysicalLibrary) (valid : file.Valid)
    (size : ValidText file.prefixBytes) {h s} (domain : Header file h) (fr : LocalFrame file h s)
    (formal : FunctionBindings.Formal) :
    let p := outputStart file.prefixBytes s
    let f := procedurePrefixFacts s.frame 0
    inputReader lib.toPhysicalWorkers file file.prefixBytes (context s) p f h.catalog formal NativeInput.ordinary [] =
      outputInput file file.prefixBytes (context s) p f h.catalog formal NativeInput.ordinary [] := by
  by_cases missing : outputStart file.prefixBytes s = 0
  · dsimp only
    unfold inputReader outputInput
    rw [missing]
    rfl
  · exact input_equal lib valid size domain fr _ (output_window fr missing).1 (output_window fr missing).2 formal

private theorem getter_zero (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (kind : FunctionBindings.ScalarKind) (left right : FunctionBindings.Formal → Nat → NativeInput.Result) :
    UserCall.implementation.eval file ctx catalog NativeInput.ordinary.mask NativeInput.ordinary.watch 0 kind left true =
      UserCall.implementation.eval file ctx catalog NativeInput.ordinary.mask NativeInput.ordinary.watch 0 kind right true := by
  unfold UserCall.Body.eval
  cases selected : UserCall.implementation.head file.text ctx catalog NativeInput.ordinary.mask 0 kind true with
  | none => rfl
  | some header =>
    obtain ⟨_, _, source⟩ := (Packages.ProtectedObjects.Getter.header_iff.mp selected).selected
    have present := source.head.1
    simp only [QualifiedNames.read, QualifiedNames.skip, ↓reduceIte, true_or,
      QualifiedNames.nameAfter] at present
    contradiction

attribute [local irreducible] UserCall.Body.eval NativeInput.Body.eval

private theorem reference_input (file : OriginalFile) (ctx : ParseContext) (catalog : Visibility.Catalog)
    (facts : ActiveFlow) (formal : FunctionBindings.Formal) (p : Nat) (bounded : p ≤ file.prefixBytes.length + 1) :
    outputInput file file.prefixBytes ctx p facts catalog formal NativeInput.ordinary [] =
      NativeInput.projected ⟨ctx, catalog, NativeInput.ordinary.watch⟩
        (NativeInput.readAt file ctx catalog NativeInput.ordinary facts ctx.flow
          (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx) formal p) := by
  unfold outputInput
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  change NativeInput.implementation.eval (NativeInput.callsAt file ctx catalog NativeInput.ordinary facts ctx.flow
    (CatalogDeclarations.lookup catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx)) formal p = _
  exact NativeInput.reached_projection bounded

private theorem output_getter {file : OriginalFile} (lib : PhysicalLibrary) {reader cells length}
    (storage : ObjectStorage) (base : OrdinaryCalls) (valid : file.Valid) (size : ValidText file.prefixBytes)
    {h s} (domain : Header file h) (fr : LocalFrame file h s) (kind : FunctionBindings.ScalarKind) :
    let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
    let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
    let p := outputStart file.prefixBytes s
    let f := procedurePrefixFacts s.frame 0
    a.getter file.prefixBytes (context s) p f h.catalog kind =
      c.getter file.prefixBytes (context s) p f h.catalog kind := by
  dsimp only
  dsimp only [completionCalls, Packages.ProtectedObjects.PackageReaders.completionCalls,
    Packages.ProtectedObjects.Completion.originalGetterCalls]
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  change UserCall.implementation.eval file (context s) h.catalog NativeInput.ordinary.mask NativeInput.ordinary.watch
      (outputStart file.prefixBytes s) kind
      (fun formal p => inputReader lib.toPhysicalWorkers file file.prefixBytes (context s) p
        (procedurePrefixFacts s.frame 0) h.catalog formal NativeInput.ordinary []) true =
    UserCall.implementation.eval file (context s) h.catalog NativeInput.ordinary.mask NativeInput.ordinary.watch
      (outputStart file.prefixBytes s) kind
      (fun formal p => outputInput file file.prefixBytes (context s) p
        (procedurePrefixFacts s.frame 0) h.catalog formal NativeInput.ordinary []) true
  by_cases missing : outputStart file.prefixBytes s = 0
  · rw [missing]
    exact getter_zero file _ _ _ _ _
  · let ctx := context s
    let facts := procedurePrefixFacts s.frame 0
    let bodies := CatalogDeclarations.lookup h.catalog ctx.arrayTypes
    let lengths := initializerLengths file.prefixBytes ctx
    let readers := reachedSource file ctx h.catalog NativeInput.ordinary.mask ctx.flow bodies lengths
    let grammar := reachedInputs file ctx NativeInput.ordinary.mask facts ctx.flow bodies
      (readers.integer .allElements facts) (readers.condition .allElements)
    have grammarRead : grammar.read = NativeInput.readAt file ctx h.catalog NativeInput.ordinary facts ctx.flow
        (CatalogDeclarations.lookup h.catalog ctx.arrayTypes) (initializerLengths file.prefixBytes ctx) := by
      dsimp only [grammar, reachedInputs, NativeInput.readAt, NativeInput.ordinary]
      rfl
    apply Packages.ProtectedObjects.Getter.input_suffix ctx h.catalog NativeInput.ordinary.mask
      NativeInput.ordinary.watch grammar kind
    · intro formal q bound
      rw [grammarRead]
      change outputInput file file.prefixBytes ctx q facts h.catalog formal NativeInput.ordinary [] = _
      exact reference_input file ctx h.catalog facts formal q bound
    · intro formal q later bound
      exact input_equal lib valid size domain fr q
        (Nat.le_trans (output_window fr missing).1 (Nat.le_of_lt later)) bound formal
    · exact (output_window fr missing).2

private theorem output_equal {file : OriginalFile} (lib : PhysicalLibrary) {reader cells length}
    (storage : ObjectStorage) (base : OrdinaryCalls) (valid : file.Valid) (size : ValidText file.prefixBytes)
    {h s} (domain : Header file h) (fr : LocalFrame file h s) (formal : PackageBindings.Formal) :
    let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
    let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
    Packages.ProtectedObjects.Completion.outputState a file.prefixBytes h.catalog formal s =
      Packages.ProtectedObjects.Completion.outputState c file.prefixBytes h.catalog formal s ∧
      ∀ out, Packages.ProtectedObjects.Completion.outputState c file.prefixBytes h.catalog formal s = some out →
        LocalFrame file h out := by
  let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
  let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
  let text := file.prefixBytes
  let p := outputStart text s
  let f := procedurePrefixFacts s.frame 0
  let param : FunctionBindings.Formal := ⟨formal.bodyName.first, formal.bodyName.after, formal.kind, formal.bounds, 0⟩
  have scalar := output_input lib valid size domain fr param
  have getter := output_getter (reader := reader) (cells := cells) (length := length)
    lib storage base valid size domain fr formal.kind
  have value : Packages.ProtectedObjects.Completion.outputValue a text (context s) h.catalog p formal =
      Packages.ProtectedObjects.Completion.outputValue c text (context s) h.catalog p formal := by
    dsimp only [Packages.ProtectedObjects.Completion.outputValue]
    rw [show a.ordinary.primitives.initialFlow (context s) = f from rfl,
      show c.ordinary.primitives.initialFlow (context s) = f from rfl]
    rw [show a.getter text (context s) p f h.catalog formal.kind = c.getter text (context s) p f h.catalog formal.kind from getter]
    rw [show a.ordinary.input text (context s) p f h.catalog param NativeInput.ordinary [] =
      c.ordinary.input text (context s) p f h.catalog param NativeInput.ordinary [] from scalar]
  constructor
  · unfold Packages.ProtectedObjects.Completion.outputState
    change (if formal.mode ≠ .output then some s else if _ then none else if _ then none else
      (Packages.ProtectedObjects.Completion.outputValue a text (context s) h.catalog p formal).bind _) = _
    rw [value]
    rfl
  · intro out parsed
    dsimp only [Packages.ProtectedObjects.Completion.outputState] at parsed
    split at parsed
    · cases parsed; exact fr
    · split at parsed
      · contradiction
      · split at parsed
        · contradiction
        · obtain ⟨value, _, rest⟩ := Option.bind_eq_some_iff.mp parsed
          split at rest
          · contradiction
          · rename_i progress
            cases rest
            have advances := Nat.lt_of_not_ge progress
            exact ⟨⟨fr.objects.reader.at_position (fixedAfter_result_bound _ _ ";" false (by decide)),
              ⟨⟨fr.objects.closed.dynamicFirst, fr.objects.closed.names, fr.objects.closed.arrayNames⟩, fr.objects.closed.pure⟩,
              fr.objects.fields⟩, Nat.le_trans fr.first (Nat.le_of_lt advances),
              fun row mem => Nat.lt_trans (fr.earlier row mem) advances⟩

attribute [local irreducible] Packages.ProtectedObjects.Completion.outputState

private theorem outputs_congr (a c : Packages.ProtectedObjects.Completion.Calls)
    (text : Source) (h : PackageHeader) (domain : InitializationFrame → Prop)
    (primitives : a.ordinary.primitives = c.ordinary.primitives)
    (step : ∀ state, domain state → ∀ formal,
      Packages.ProtectedObjects.Completion.outputState a text h.catalog formal state =
        Packages.ProtectedObjects.Completion.outputState c text h.catalog formal state ∧
      ∀ out, Packages.ProtectedObjects.Completion.outputState c text h.catalog formal state = some out → domain out)
    (s : InitializationFrame) (known : domain s) :
    Packages.ProtectedObjects.Completion.installOutputs a text h h.catalog s =
      Packages.ProtectedObjects.Completion.installOutputs c text h h.catalog s := by
  have fold (indices : List Nat) (state : InitializationFrame) (ready : domain state) :
      indices.foldlM (fun next i => Packages.ProtectedObjects.Completion.outputState a text h.catalog
        (h.signature.info.parameterAt i) next) state =
      indices.foldlM (fun next i => Packages.ProtectedObjects.Completion.outputState c text h.catalog
        (h.signature.info.parameterAt i) next) state := by
    induction indices generalizing state with
    | nil => rfl
    | cons i rest ih =>
      simp only [List.foldlM_cons, Option.bind_eq_bind]
      have same := step state ready (h.signature.info.parameterAt i)
      rw [same.1]
      cases parsed : Packages.ProtectedObjects.Completion.outputState c text h.catalog
          (h.signature.info.parameterAt i) state with
      | none => rfl
      | some next => exact ih next (same.2 next parsed)
  dsimp only [Packages.ProtectedObjects.Completion.installOutputs]
  rw [primitives, fold (formalIndices h.item) s known]

theorem outputs_equal {file : OriginalFile} (lib : PhysicalLibrary) {reader cells length}
    (storage : ObjectStorage) (base : OrdinaryCalls) (valid : file.Valid) (size : ValidText file.prefixBytes)
    {h s} (domain : Header file h) (fr : LocalFrame file h s) :
    let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
    let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
    Packages.ProtectedObjects.Completion.installOutputs a file.prefixBytes h h.catalog s =
      Packages.ProtectedObjects.Completion.installOutputs c file.prefixBytes h h.catalog s := by
  let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
  let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
  exact outputs_congr a c file.prefixBytes h (LocalFrame file h) rfl
    (fun _ ready formal => output_equal (reader := reader) (cells := cells) (length := length)
      lib storage base valid size domain ready formal) s fr

attribute [local irreducible] Packages.ProtectedObjects.Completion.installOutputs

private theorem local_begun {file : OriginalFile} {length reader cells base h s}
    (fr : LocalFrame file h s) (opening : fixedAfter file.prefixBytes s.frame.position "begin" true ≠ 0) :
    LocalFrame file h (begun (Packages.ProtectedObjects.PackageReaders.ordinary file length reader cells base) file.prefixBytes s) := by
  have win := fixed_window (by decide : 0 < "begin".toList.length) opening
  exact ⟨⟨fr.objects.reader.at_position win.2, ⟨⟨fr.objects.closed.dynamicFirst, fr.objects.closed.names,
    fr.objects.closed.arrayNames⟩, fr.objects.closed.pure⟩, fr.objects.fields⟩,
    Nat.le_trans fr.first (Nat.le_of_lt win.1), fun row mem => Nat.lt_trans (fr.earlier row mem) win.1⟩

private theorem after_outputs {file : OriginalFile} {length reader cells base globals info locals ready}
    (size : ValidText file.prefixBytes) (prior : Prefix file globals info)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (hdom : Header file (ExpressionFunctions.packageHeader file.prefixBytes globals info))
    (fr : let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
      LocalFrame file h (begun (Packages.ProtectedObjects.PackageReaders.ordinary file length reader cells base) file.prefixBytes locals))
    (outputs : let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
      let c := Packages.ProtectedObjects.PackageReaders.ordinary file length reader cells base
      Packages.ProtectedObjects.Completion.installOutputs
        (Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base) file.prefixBytes h h.catalog (begun c file.prefixBytes locals) = some ready)
    (checked : (Packages.ProtectedObjects.PackageReaders.ordinary file length reader cells base).primitives.validState file.prefixBytes ready.frame = true) :
    ControlNative.PackageBody.Frame file (ExpressionFunctions.packageHeader file.prefixBytes globals info) ready := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  let c := Packages.ProtectedObjects.PackageReaders.ordinary file length reader cells base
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
  have installed := Packages.ProtectedObjects.OrdinarySource.install_output_fields reader c.primitives
    (calls := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base)
    rfl fields hdom.typed apart outputs
  exact installed.checked checked hdom.typed
    (states ▸ prior.declarations) (states ▸ prior.bounds)


/-- Current body entry selects the actual effect mode. In particular, protected
procedures retain the action role with both effect permissions disabled. -/
theorem current_entry {file : OriginalFile} (lib : PhysicalLibrary) {length reader cells base h s}
    (valid : file.Valid) (size : ValidText file.prefixBytes) (dom : Header file h)
    (reached : ControlNative.PackageBody.Frame file h s) :
    let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
    let ctx := Packages.ProtectedObjects.Completion.context c h s
    let scope : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, ctx, h.catalog, {}⟩
    let machine := ControlNative.PackageBody.machine file ctx h.catalog
      (fun cat => CatalogDeclarations.lookup cat ctx.arrayTypes)
    ControlNative.Application.PhysicalEntry lib.toPhysicalWorkers machine scope
      (Packages.ProtectedObjects.Completion.input c h s) := by
  let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
  let ctx := Packages.ProtectedObjects.Completion.context c h s
  let sc : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, ctx, h.catalog, {}⟩
  let tables := fun cat => CatalogDeclarations.lookup cat ctx.arrayTypes
  let machine := ControlNative.PackageBody.machine file ctx h.catalog tables
  let root := ClosedPhysical.nativeContext ctx
  have sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ s.frame.names, name.staticLength ≤ maxSourceLength
    rw [reached.closed.names]
    exact fun _ member => False.elim (List.not_mem_nil member)
  have workers := WorkerScanner.packedBodyWorkerFamily lib (file := file) root h.catalog valid size rfl sizes
    (FunctionBindings.valid_empty _) dom.localFrame.objects.reader.native.base.2.2.2.2.2.2.2.1
    dom.within dom.typed (RoutineCatalogNative.header_formals_typed h dom.typed) dom.writes
    (bodies := tables h.catalog) (fun _ => rfl)
  have native := reached.statementFrame.native s.initialized h.allowsEffects
  have contextRead : c.ordinary.primitives.contextFor = Predicate.contextFor := rfl
  have bodyRead : c.ordinary.primitives.bodyFor = Predicate.bodyFor := rfl
  have known : Predicate.Native.ValidContext file.prefixBytes root ∧
      Predicate.Native.ValidFlow root (Packages.ProtectedObjects.Completion.input c h s).scan.facts := native
  have rootEq : machine.root = root := rfl
  have ctxEq : machine.native sc = root := rfl
  have contexts (held : h.inAction = false) : ctx = bodyContext h s := by
    have effect : h.allowsEffects = decide (h.item.kind = .procedure) := by simp [PackageHeader.allowsEffects, held]
    dsimp only [ctx, Packages.ProtectedObjects.Completion.context, completionContextOf]
    rw [contextRead, effect]
    rfl
  have inputs (held : h.inAction = false) : Packages.ProtectedObjects.Completion.input c h s = input h s := by
    have effect : h.allowsEffects = decide (h.item.kind = .procedure) := by simp [PackageHeader.allowsEffects, held]
    dsimp only [Packages.ProtectedObjects.Completion.input]
    rw [bodyRead, effect]
    rfl
  refine ⟨?_, ?_, ?_, rootEq ▸ workers, ctxEq ▸ known.1, ctxEq ▸ known.2⟩
  · change ControlNative.Application.Family (ControlNative.PackageBody.machine file ctx h.catalog tables)
      ⟨file.prefixBytes, ctx, h.catalog, {}⟩
    cases held : h.inAction with
    | false =>
      rw [contexts held]
      exact reached.family tables
    | true =>
      rw [show ctx = Packages.ProtectedObjects.ActionSource.context s from
        Packages.ProtectedObjects.ActionSource.current_context c h s held contextRead]
      exact Packages.ProtectedObjects.ActionSource.family reached tables
  · change (ControlNative.PackageBody.machine file ctx h.catalog tables).Entry
      ⟨file.prefixBytes, ctx, h.catalog, {}⟩ (Packages.ProtectedObjects.Completion.input c h s)
    cases held : h.inAction with
    | false =>
      rw [contexts held, inputs held]
      exact reached.entry valid tables
    | true =>
      rw [show ctx = Packages.ProtectedObjects.ActionSource.context s from
        Packages.ProtectedObjects.ActionSource.current_context c h s held contextRead,
        Packages.ProtectedObjects.ActionSource.current_input c h s held bodyRead]
      exact Packages.ProtectedObjects.ActionSource.entry reached valid held tables
  · intro _
    exact reached.earlier

theorem scan_and_return {file : OriginalFile} (lib : PhysicalLibrary) {length reader cells}
    (storage : ObjectStorage) (base : OrdinaryCalls) {h s}
    (valid : file.Valid) (size : ValidText file.prefixBytes) (dom : Header file h)
    (reached : ControlNative.PackageBody.Frame file h s) :
    let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
    let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
    let ctx := Packages.ProtectedObjects.Completion.context c h s
    let out := Packages.ProtectedObjects.Completion.bodyScan c file.prefixBytes h s
    Packages.ProtectedObjects.Completion.bodyScan a file.prefixBytes h s = out ∧
      (out.scan.position ≠ 0 → returned lib.toPhysicalWorkers file file.prefixBytes ctx out.scan (mark h) h.catalog =
        ClosedPhysical.returned file file.prefixBytes ctx out.scan (mark h) h.catalog) := by
  dsimp only
  let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
  let ctx := Packages.ProtectedObjects.Completion.context c h s
  let sc : ControlNative.Ordinary.Scope := ⟨file.prefixBytes, ctx, h.catalog, {}⟩
  let tables := fun cat => CatalogDeclarations.lookup cat ctx.arrayTypes
  let m := ControlNative.PackageBody.machine file ctx h.catalog tables
  let root := ClosedPhysical.nativeContext ctx
  let stop := if h.item.kind = .function then BodyStop.returnOnly else .endOnly
  let required := decide (h.item.kind = .procedure) && !s.initialized
  let site : ControlNative.Application.Invocation :=
    ⟨.tail stop required, sc, Packages.ProtectedObjects.Completion.input c h s⟩
  let out := ControlNative.Application.fullScan m site
  have entry := current_entry (length := length) (reader := reader) (cells := cells) (base := base)
    lib valid size dom reached
  have observed : Packages.ProtectedObjects.Completion.bodyScan c file.prefixBytes h s = out := by
    change Packages.ProtectedObjects.PackageReaders.body file file.prefixBytes ctx
      (Packages.ProtectedObjects.Completion.input c h s) stop required h.catalog {} = out
    unfold Packages.ProtectedObjects.PackageReaders.body
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    rfl
  rw [observed]
  constructor
  · change body lib.toPhysicalWorkers file file.prefixBytes ctx _ _ _ _ _ = out
    unfold body
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact ApplicationScanReader.full_read_equal lib m site (fun _ => rfl) entry
  · intro live
    have result := (ControlNative.Application.fullScan_result lib m site (fun _ => rfl) m.layout entry live).1
    have ctxEq : m.native sc = root := rfl
    have flow : Predicate.Native.ValidFlow root out.scan.facts := ctxEq ▸ result.ready.flow
    have sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength := by
      change ∀ name ∈ s.frame.names, name.staticLength ≤ maxSourceLength
      rw [reached.closed.names]
      exact fun _ member => False.elim (List.not_mem_nil member)
    have reads := Application.completionContextReaders lib h root valid size dom.localFrame.objects.reader
      (ctxEq ▸ entry.context) rfl sizes dom.within dom.typed dom.writes out.scan.facts flow
    have modeled : root.model = ctx := ClosedPhysical.nativeContext_model ctx reached.closed_context.noArguments
    let p := fixedAfter file.prefixBytes out.scan.position "return" true
    unfold returned ClosedPhysical.returned
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    unfold RoutineReturn.native
    by_cases absent : p = 0
    · simp only [RoutineReturn.implementation, RoutineReturn.Tree.eval,
        show fixedAfter file.prefixBytes out.scan.position "return" true = 0 from absent, ↓reduceIte]
    · have advanced := model_fixed_advances file.prefixBytes out.scan.position "return" true
        result.ready.entry.bounded (by decide) absent
      have read := reads NativeInput.ordinary (.inl ⟨rfl, rfl⟩) True.intro p
        (Nat.le_trans result.ready.entry.started (Nat.le_of_lt advanced))
        (fixedAfter_result_bound _ _ _ _ (by decide))
      simp only [RoutineReturn.implementation, RoutineReturn.Tree.eval,
        show fixedAfter file.prefixBytes out.scan.position "return" true ≠ 0 from absent, ↓reduceIte]
      have input := read.2.2 (RoutineReturn.formal (mark h))
      rw [modeled] at input
      exact input

attribute [local irreducible] Packages.ProtectedObjects.Completion.bodyScan
  Packages.ProtectedObjects.Completion.checkedReturn

private theorem checked_return_congr (a c : Packages.ProtectedObjects.Completion.Calls)
    (text : Source) (h : PackageHeader) (ctx : ParseContext) (out : ApplicationScan)
    (primitives : a.ordinary.primitives = c.ordinary.primitives)
    (returned : out.scan.position ≠ 0 →
      a.ordinary.returned text ctx out.scan (mark h) h.catalog =
        c.ordinary.returned text ctx out.scan (mark h) h.catalog) :
    Packages.ProtectedObjects.Completion.checkedReturn a text h ctx out =
      Packages.ProtectedObjects.Completion.checkedReturn c text h ctx out := by
  unfold Packages.ProtectedObjects.Completion.checkedReturn
  by_cases failed : out.scan.position = 0
  · simp only [failed, ↓reduceIte]
  · simp only [failed, ↓reduceIte]
    rw [returned failed, primitives]

private theorem ordinary_congr (a c : Packages.ProtectedObjects.Completion.Calls)
    (text : Source) (globals : ParserState) (h : PackageHeader)
    (primitives : a.ordinary.primitives = c.ordinary.primitives)
    (localsRead : enteredLocals a.ordinary text h h.catalog {frame := h.frame} =
      enteredLocals c.ordinary text h h.catalog {frame := h.frame})
    (outputsRead : ∀ locals, enteredLocals c.ordinary text h h.catalog {frame := h.frame} = some locals →
      Packages.ProtectedObjects.Completion.installOutputs a text h h.catalog (begun c.ordinary text locals) =
        Packages.ProtectedObjects.Completion.installOutputs c text h h.catalog (begun c.ordinary text locals))
    (bodyRead : ∀ locals, enteredLocals c.ordinary text h h.catalog {frame := h.frame} = some locals →
      ∀ ready, Packages.ProtectedObjects.Completion.installOutputs c text h h.catalog
          (begun c.ordinary text locals) = some ready →
        c.ordinary.primitives.validState text ready.frame = true →
        Packages.ProtectedObjects.Completion.bodyScan a text h ready =
          Packages.ProtectedObjects.Completion.bodyScan c text h ready ∧
        Packages.ProtectedObjects.Completion.checkedReturn a text h
            (Packages.ProtectedObjects.Completion.context c h ready)
            (Packages.ProtectedObjects.Completion.bodyScan c text h ready) =
          Packages.ProtectedObjects.Completion.checkedReturn c text h
            (Packages.ProtectedObjects.Completion.context c h ready)
            (Packages.ProtectedObjects.Completion.bodyScan c text h ready)) :
    Packages.ProtectedObjects.Completion.ordinary a text globals h =
      Packages.ProtectedObjects.Completion.ordinary c text globals h := by
  have beginEq (locals : InitializationFrame) : begun a.ordinary text locals = begun c.ordinary text locals := by
    unfold begun
    rw [primitives]
  have contextEq (ready : InitializationFrame) : Packages.ProtectedObjects.Completion.context a h ready =
      Packages.ProtectedObjects.Completion.context c h ready := by
    unfold Packages.ProtectedObjects.Completion.context
    rw [primitives]
  have endingEq : Packages.ProtectedObjects.Completion.checkedEnding a text globals h =
      Packages.ProtectedObjects.Completion.checkedEnding c text globals h := by
    funext scanned
    unfold Packages.ProtectedObjects.Completion.checkedEnding PackageNative.checkedEnding
    rw [primitives]
  simp only [Packages.ProtectedObjects.Completion.ordinary, Packages.ProtectedObjects.Completion.tree,
    Packages.ProtectedObjects.Completion.Tree.eval]
  rw [localsRead]
  cases decls : enteredLocals c.ordinary text h h.catalog {frame := h.frame} with
  | none => rfl
  | some locals =>
    simp only [Option.bind_some]
    rw [beginEq, outputsRead locals decls]
    cases outputs : Packages.ProtectedObjects.Completion.installOutputs c text h h.catalog
        (begun c.ordinary text locals) with
    | none => rfl
    | some ready =>
      simp only [Option.bind_some]
      rw [primitives]
      by_cases checked : c.ordinary.primitives.validState text ready.frame = true
      · simp only [checked, ↓reduceIte, Option.bind_eq_bind]
        have same := bodyRead locals decls ready outputs checked
        rw [same.1, contextEq, same.2, endingEq]
      · rw [ite_eq_right checked, ite_eq_right checked]

private theorem ordinary_equal {file : OriginalFile} (lib : PhysicalLibrary) {length reader cells}
    (storage : ObjectStorage) (base : OrdinaryCalls) {globals info} (valid : file.Valid)
    (size : ValidText file.prefixBytes) (prior : Prefix file globals info)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (dom : Header file (ExpressionFunctions.packageHeader file.prefixBytes globals info)) :
    let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
    let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
    let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
    Packages.ProtectedObjects.Completion.ordinary a file.prefixBytes globals h =
      Packages.ProtectedObjects.Completion.ordinary c file.prefixBytes globals h := by
  let text := file.prefixBytes
  let h := ExpressionFunctions.packageHeader text globals info
  let a := completionCalls lib.toPhysicalWorkers file length reader cells storage base
  let c := Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base
  have localRead := locals_equal lib reader length cells storage base valid size dom _ dom.localFrame
  change enteredLocals a.ordinary text h h.catalog {frame := h.frame} =
    enteredLocals c.ordinary text h h.catalog {frame := h.frame} ∧
    ∀ final, enteredLocals c.ordinary text h h.catalog {frame := h.frame} = some final →
      LocalFrame file h final ∧ fixedAfter text final.frame.position "begin" true ≠ 0 at localRead
  apply ordinary_congr a c text globals h rfl localRead.1
  · intro locals decls
    obtain ⟨fr, began⟩ := localRead.2 locals decls
    have started := local_begun (length := length) (reader := reader) (cells := cells) (base := base) fr began
    exact outputs_equal (reader := reader) (cells := cells) (length := length)
      lib storage base valid size dom started
  · intro locals decls ready outputs checked
    obtain ⟨fr, began⟩ := localRead.2 locals decls
    have started := local_begun (length := length) (reader := reader) (cells := cells) (base := base) fr began
    have reached := after_outputs size prior signed dom started outputs checked
    have same := scan_and_return (length := length) (reader := reader) (cells := cells)
      lib storage base valid size dom reached
    refine ⟨same.1, ?_⟩
    exact checked_return_congr a c text h (Packages.ProtectedObjects.Completion.context c h ready)
      (Packages.ProtectedObjects.Completion.bodyScan c text h ready) rfl same.2

/-- Complete physical/current equality on the structural domain reached by
the unit. The result includes each partially written metadata table when the
signature, output prefix, scanner or footer rejects. No ordinary-only premise
or accepted final package is required. -/
theorem equal {file : OriginalFile} (r : Application.PackedReaders) {length reader cells}
    (storage : ObjectStorage) (base : OrdinaryCalls) {globals info} (valid : file.Valid)
    (size : ValidText file.prefixBytes) (prior : Prefix file globals info) :
    completion r.physical.toPhysicalWorkers file length reader cells storage base file.prefixBytes globals info =
      Packages.ProtectedObjects.PackageReaders.completion file length reader cells base
        file.prefixBytes globals info := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  unfold completion Packages.ProtectedObjects.PackageReaders.completion Packages.ProtectedObjects.Completion.run
  by_cases full : info.completed ≥ info.routines.length
  · simp only [full, ↓reduceIte]
  · simp only [full, ↓reduceIte]
    by_cases noSignature : h.signature.header.position = 0
    · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.header.position = 0
        from noSignature, ↓reduceIte]
    · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.header.position ≠ 0
        from noSignature, ↓reduceIte]
      by_cases rejected : formalRangeRejected h.signature.info h.item = true
      · simp only [show formalRangeRejected (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.info
            (ExpressionFunctions.packageHeader file.prefixBytes globals info).item = true from rejected, ↓reduceIte]
      · simp only [show formalRangeRejected (ExpressionFunctions.packageHeader file.prefixBytes globals info).signature.info
            (ExpressionFunctions.packageHeader file.prefixBytes globals info).item = false from Bool.eq_false_iff.mpr rejected,
            Bool.false_eq_true, ↓reduceIte]
        by_cases missing : h.frame.position = 0
        · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position = 0
            from missing, ↓reduceIte]
        · simp only [show (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position ≠ 0
            from missing, ↓reduceIte]
          have dom := header size prior (Nat.lt_of_not_ge full) noSignature missing
          have arms : Packages.ProtectedObjects.Completion.arm (expression r.physical.toPhysicalWorkers file)
                (completionCalls r.physical.toPhysicalWorkers file length reader cells storage base)
                file.prefixBytes globals h =
              Packages.ProtectedObjects.Completion.arm (MainPhysical.expression file)
                (Packages.ProtectedObjects.PackageReaders.completionCalls file length reader cells base)
                file.prefixBytes globals h := by
            unfold Packages.ProtectedObjects.Completion.arm
            by_cases chosen : selected file.prefixBytes h
            · rw [ite_eq_left chosen, ite_eq_left chosen]
              unfold Packages.ProtectedObjects.Completion.expression
              by_cases locked : h.inAction = true
              · simp only [locked, ↓reduceIte]
              · simp only [Bool.eq_false_iff.mpr locked, Bool.false_eq_true, ↓reduceIte]
                have native : ClosedPhysical.nativeContext h.context = (expressionInputs file h).context :=
                  local_context dom.localFrame
                have value : expression r.physical.toPhysicalWorkers file file.prefixBytes h.context h.frame.position
                    (mark h) h.catalog =
                    MainPhysical.expression file file.prefixBytes h.context h.frame.position (mark h) h.catalog := by
                  unfold expression
                  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl, native]
                  exact physicalExpression r h valid size dom.localFrame.objects.reader dom.localFrame.first
                    dom.within dom.typed dom.writes
                rw [value]
            · rw [ite_eq_right chosen, ite_eq_right chosen]
              exact ordinary_equal r.physical storage base valid size prior noSignature dom
          rw [arms]

end Silver.ScalarFunctions.Initializers.MainPhysical.WorkerScanner.PackageCompletion
end
