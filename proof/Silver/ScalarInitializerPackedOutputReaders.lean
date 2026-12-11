module

public import Silver.ScalarInitializerPackedReaderDeclarations
public import Silver.ScalarInitializerPhysicalBodySite
public import Silver.ScalarControlPackageOutputExecution
public import Silver.ScalarControlPackageReachedFrame
public import Silver.ScalarCallRoutineCatalogRepresentation

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Packages Occurrence Occurrence.Mixed ExpressionFunctions
open PackageNative ConditionNative ConditionNative.Reached ControlNative.PackageBody
open ApplicationPackageBodies ApplicationPackageDeclarations ApplicationPackageRoutineSources

/-- Package statements retain the header's catalogue when entering nested
scopes with additional scalar names. -/
theorem completionContextReaders {file : OriginalFile} (physical : PhysicalLibrary) (h : PackageHeader)
    (c : Predicate.Native.Context) (original : file.Valid) (size : ValidText file.prefixBytes)
    (header : ReaderFrame file.prefixBytes h.frame) (valid : Predicate.Native.ValidContext file.prefixBytes c)
    (body : c.elaborating = false) (names : ∀ name ∈ c.names, name.staticLength ≤ maxSourceLength)
    (within : h.catalog.library.completed ≤ h.catalog.library.routines.length)
    (typed : h.catalog.library.Typed) (writes : CompletedFunctionWrites h.catalog.library)
    (f : ActiveFlow) (flow : Predicate.Native.ValidFlow c f) :
    BodyReaders physical.toPhysicalWorkers file c h.catalog f := by
  let rows := CatalogDeclarations.packageRows (ApplicationPackageCalls.completedEnvironment h.catalog.library)
  exact bodyReaders physical (file := file) c h.catalog (signatureRows h.catalog c.arrayTypes) rows emptyFrame
    original size valid body names
    (FunctionBindings.valid_empty _) header.native.base.2.2.2.2.2.2.2.1 within typed
    (RoutineCatalogNative.header_formals_typed h typed) (signatureRows_match ..) (CatalogDeclarations.packageRows_summaries _)
    (CatalogDeclarations.physicalDeclarations h.catalog _ within writes) f flow

/-- Package_Completion_At preserves the header catalogue and resets the
declaration count when it enters the output prefix and the routine body. -/
theorem completionReaders {file : OriginalFile} (physical : PhysicalLibrary) (h : PackageHeader)
    (s : InitializationFrame) (original : file.Valid) (size : ValidText file.prefixBytes)
    (header : ReaderFrame file.prefixBytes h.frame) (framed : ReaderFrame file.prefixBytes s.frame)
    (within : h.catalog.library.completed ≤ h.catalog.library.routines.length)
    (typed : h.catalog.library.Typed) (writes : CompletedFunctionWrites h.catalog.library)
    (f : ActiveFlow) (flow : Predicate.Native.ValidFlow (ApplicationPackageCompletion.nativeContext s) f) :
    BodyReaders physical.toPhysicalWorkers file (ApplicationPackageCompletion.nativeContext s) h.catalog f :=
  completionContextReaders physical h _ original size header (ApplicationPackageCompletion.context_valid s framed)
    rfl (fun name member => (framed.typed.names name member).1) within typed writes f flow

/-- Output initializers use the closed prefix, before the routine kind selects
the statement body's effect mode. -/
theorem completionPrefixFlow {text : Source} (s : InitializationFrame) (framed : ReaderFrame text s.frame) :
    Predicate.Native.ValidFlow (ApplicationPackageCompletion.nativeContext s) (procedurePrefixFacts s.frame 0) :=
  ⟨Adapter.initialFacts_bounded _, functionFrame_flowReady 0 framed.native.base framed.native.ready _⟩

/-- The native output RHS uses the named formal, its assignment cursor,
Ordinary_Input and Empty_Values before any writable output is appended. -/
def PackageOutputRead (workers : PhysicalWorkers) (file : OriginalFile) (catalog : Visibility.Catalog)
    (row : OutputPrefix.Row) : Prop :=
  let c := ApplicationPackageCompletion.nativeContext {frame := row.frame}
  let args : Workers.Inputs := ⟨file.prefixBytes, c, ArrayBindings.InitializerCells.ofList [], catalog, NativeInput.ordinary⟩
  let f := procedurePrefixFacts row.frame 0
  let formal := procedurePrefixFormal row.formal
  let p := OutputPrefix.inputStart file.prefixBytes row.frame
  NativeInput.implementation.eval (workers.inputCalls file args f) formal p =
    outputInput file file.prefixBytes (procedurePrefixContext row.frame 0) p f catalog formal NativeInput.ordinary []

attribute [local irreducible] NativeInput.callsAt CatalogDeclarations.lookup

theorem packedOutputReads {file : OriginalFile} (physical : PhysicalLibrary) (h : PackageHeader)
    (original : file.Valid) (size : ValidText file.prefixBytes) (header : ReaderFrame file.prefixBytes h.frame)
    (within : h.catalog.library.completed ≤ h.catalog.library.routines.length)
    (typed : h.catalog.library.Typed) (writes : CompletedFunctionWrites h.catalog.library)
    {static indices s rows out}
    (source : OutputsAt file h.signature.info h.catalog static indices s rows out)
    (framed : ReaderFrame file.prefixBytes s.frame) (start : file.first ≤ s.frame.position) :
    ∀ row ∈ rows, PackageOutputRead physical.toPhysicalWorkers file h.catalog row := by
  induction source with
  | nil => simp
  | skip _ _ ih => exact ih framed start
  | @add i _ s next rows out v actual _ ih =>
    have nextBound : next.frame.position ≤ file.prefixBytes.length + 1 := by
      rw [actual.following]
      exact fixedAfter_result_bound _ _ _ _ (by decide)
    have later : ReaderFrame file.prefixBytes next.frame := actual.fields ▸ framed.at_position nextBound
    refine List.forall_mem_cons.mpr ⟨?_, ih later (Nat.le_trans start (Nat.le_of_lt actual.progress))⟩
    let c := ApplicationPackageCompletion.nativeContext s
    let f := procedurePrefixFacts s.frame 0
    let p := outputStart file.prefixBytes s
    have reads := completionReaders physical h s original size header framed within typed writes f
      (completionPrefixFlow s framed)
    have after := reads NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) True.intro p (Nat.le_trans start (Nat.le_of_lt (actual.start framed.cursor)))
      (fixedAfter_result_bound _ _ _ _ (by decide))
    unfold PackageOutputRead outputInput
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact after.2.2 (procedurePrefixFormal (outputFormal (h.signature.info.parameterAt i)))

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
