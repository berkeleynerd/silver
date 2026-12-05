module

public import Silver.ScalarInitializerPackedBodyWorkers
public import Silver.ScalarInitializerPackedOrdinaryReaders

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.MainPhysical.Application
open Compose Compose.Expressions Predicate Occurrence Occurrence.Mixed ExpressionFunctions
open PackageNative ConditionNative ConditionNative.Reached ControlNative.PackageBody ApplicationPackageBodies
open ApplicationPackageDeclarations ApplicationPackageRoutineSources

noncomputable def packageReturnWorker (w : PhysicalWorkers) (file : OriginalFile) (h : PackageHeader)
    (s : InitializationFrame) (out : ApplicationPackages.ApplicationScan) : NativeInput.Result :=
  let c := ApplicationPackageCompletion.routineContext h.item s
  let args : Workers.Inputs := ⟨file.prefixBytes, c, ArrayBindings.InitializerCells.ofList [], h.catalog, NativeInput.ordinary⟩
  RoutineReturn.implementation.eval (w.inputCalls file args out.scan.facts) (mark h)
    (fixedAfter file.prefixBytes out.scan.position "return" true)

def PackageReturnRead (w : PhysicalWorkers) (file : OriginalFile) (h : PackageHeader)
    (s : InitializationFrame) (out : ApplicationPackages.ApplicationScan) : Prop :=
  packageReturnWorker w file h s out = ClosedPhysical.returned file file.prefixBytes (bodyContext h s) out.scan (mark h) h.catalog

private theorem packageReturnRead {file h s out w}
    (reads : BodyReaders w file (ApplicationPackageCompletion.routineContext h.item s) h.catalog out.scan.facts)
    (first : file.first ≤ out.scan.position) (limit : out.scan.position ≤ file.prefixBytes.length + 1) :
    PackageReturnRead w file h s out := by
  let q := fixedAfter file.prefixBytes out.scan.position "return" true
  unfold PackageReturnRead packageReturnWorker ClosedPhysical.returned
  rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
  unfold RoutineReturn.native
  by_cases absent : q = 0
  · simp only [RoutineReturn.implementation, RoutineReturn.Tree.eval, show fixedAfter file.prefixBytes out.scan.position "return" true = 0 from absent, ↓reduceIte]
  · have started := model_fixed_advances file.prefixBytes out.scan.position "return" true limit (by decide) absent
    have actual := reads NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) True.intro q (Nat.le_trans first (Nat.le_of_lt started))
      (fixedAfter_result_bound _ _ _ _ (by decide))
    have model : (ApplicationPackageCompletion.routineContext h.item s).model = bodyContext h s := rfl
    simp only [RoutineReturn.implementation, RoutineReturn.Tree.eval, show fixedAfter file.prefixBytes out.scan.position "return" true ≠ 0 from absent, ↓reduceIte]
    rw [← model]
    exact actual.2.2 (RoutineReturn.formal (mark h))

/-- Project the actual native return reader onto the same parsed operand in
the selected body context and the installed declaration tables. -/
private theorem packageReturnValue {file h s out w static v}
    (returned : PackageReturnRead w file h s out)
    (same : SameDeclarations (CatalogDeclarations.lookup h.catalog (bodyContext h s).arrayTypes) static)
    (read : RoutineReturn.read file (bodyContext h s) h.catalog out.scan static
      (initializerLengths file.prefixBytes (bodyContext h s)) (mark h) = some v) :
    packageReturnWorker w file h s out = NativeInput.parsedResult ⟨bodyContext h s, h.catalog, none⟩ v := by
  let ctx := bodyContext h s
  calc
    packageReturnWorker w file h s out = ClosedPhysical.returned file file.prefixBytes ctx out.scan (mark h) h.catalog := returned
    _ = RoutineReturn.native file ctx h.catalog out.scan static (initializerLengths file.prefixBytes ctx) (mark h) := by
      unfold ClosedPhysical.returned
      rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
      dsimp only [RoutineReturn.native]
      rw [NativeInput.callsAt_declarations file ctx h.catalog NativeInput.ordinary out.scan.facts ctx.flow
        (initializerLengths file.prefixBytes ctx) same]
    _ = NativeInput.projected ⟨ctx, h.catalog, none⟩
        (RoutineReturn.read file ctx h.catalog out.scan static (initializerLengths file.prefixBytes ctx) (mark h)) :=
      RoutineReturn.native_projection
    _ = NativeInput.parsedResult ⟨ctx, h.catalog, none⟩ v :=
      congrArg (NativeInput.projected ⟨ctx, h.catalog, none⟩) read

structure InstalledBodyWorkers (w : PhysicalWorkers) (file : OriginalFile) (h : PackageHeader)
    (i : Installation) (static : Bodies) : Prop where
  flow : Predicate.Native.ValidFlow (ApplicationPackageCompletion.routineContext h.item i.ready) (scanned file h i.ready).scan.facts
  source : let out := scanned file h i.ready
    let machine := ControlNative.PackageBody.bodyMachine file h i.ready static
    ControlNative.SourceTree.CheckedTrace (ControlNative.Application.sourceStep machine)
      (ControlNative.Application.WorkerSite w machine) (.range (scope file h i.ready) (input h i.ready) out.scan.position) i.code.statements
  returned : h.item.kind = .function → PackageReturnRead w file h i.ready (scanned file h i.ready)
  value : ∀ v, i.code.result = some v → packageReturnWorker w file h i.ready (scanned file h i.ready) =
    NativeInput.parsedResult ⟨bodyContext h i.ready, h.catalog, none⟩ v

theorem installationBodyWorkers {file : OriginalFile} {length reader cells base globals info env out specText specEnd seeds i constants}
    (physical : PhysicalLibrary) (original : file.Valid) (size : ValidText file.prefixBytes)
    (before : RoutineFrameFacts specText constants file.prefixBytes globals info) (started : file.first ≤ globals.position)
    (room : info.completed < info.routines.length)
    (signed : (readSignature file.prefixBytes globals info true).header.position ≠ 0)
    (present : (ExpressionFunctions.packageHeader file.prefixBytes globals info).frame.position ≠ 0)
    (within : (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.completed ≤
      (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.routines.length)
    (prior : PrefixFacts info env.functions env.library) (noLocals : env.functions.locals = [])
    (typed : (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library.Typed)
    (writes : CompletedFunctionWrites (ExpressionFunctions.packageHeader file.prefixBytes globals info).catalog.library)
    (installed : PackageCompletionReads physical.toPhysicalWorkers file (ExpressionFunctions.packageHeader file.prefixBytes globals info) i)
    (source : Installation.Original i file (ordinaryCalls file length reader cells base) globals info specText specEnd seeds env out) :
    InstalledBodyWorkers physical.toPhysicalWorkers file (ExpressionFunctions.packageHeader file.prefixBytes globals info) i
      (env.functions.bodies (Packages.initialState info.stateSchema)) := by
  let h := ExpressionFunctions.packageHeader file.prefixBytes globals info
  let s := i.ready
  let sc := scope file h s
  let root := ApplicationPackageCompletion.routineContext h.item s
  let static := env.functions.bodies (Packages.initialState info.stateSchema)
  let raw := machine file (bodyContext h s) h.catalog (fun cat => CatalogDeclarations.lookup cat (bodyContext h s).arrayTypes)
  let tables := ControlNative.Ordinary.atCatalog raw.sources.bodies h.catalog static
  let m := ControlNative.PackageBody.bodyMachine file h s static
  let term := scanned file h s
  let stop : BodyStop := if h.item.kind = .function then .returnOnly else .endOnly
  let required := decide (h.item.kind = .procedure) && !s.initialized
  have reached := reached_frame size before started signed present source.localsRead source.outputsRead source.valid
  have header := packageHeader_frame size before.framed before.typed
  have native : m.root = root := packageNativeContext reached
  have ctx : m.native sc = root := native
  obtain ⟨same, _, _⟩ := header_tables (file := file) (globals := globals) prior noLocals room s
  have rebound : SameDeclarations (CatalogDeclarations.lookup h.catalog root.arrayTypes) (m.sources.bodies h.catalog) := by
    change SameDeclarations _ (tables h.catalog)
    rw [show tables h.catalog = static from ControlNative.Ordinary.atCatalog_selected ..]; exact same
  have sizes : ∀ name ∈ root.names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ i.ready.frame.names, name.staticLength ≤ maxSourceLength
    rw [reached.closed.names]; exact fun _ absent => False.elim (List.not_mem_nil absent)
  have workers := packedBodyWorkerFamily physical (file := file) root h.catalog original size rfl sizes (FunctionBindings.valid_empty _)
    header.native.base.2.2.2.2.2.2.2.1 within typed (RoutineCatalogNative.header_formals_typed h typed) writes rebound
  have entry : ControlNative.Application.PhysicalEntry physical.toPhysicalWorkers m sc (input h s) :=
    ⟨reached.family tables, reached.entry original tables, reached.prior, native ▸ workers,
      ctx ▸ installed.contextValid, ctx ▸ installed.initialFlow⟩
  have equal : term = ControlNative.Application.body m sc (input h s) stop required := by
    unfold term scanned tail
    rw [show CatalogOperands.fileAt file file.prefixBytes = file from ite_eq_left rfl]
    exact ControlNative.Application.body_at_catalog raw sc same (input h s) stop required
  have positive : term.scan.position ≠ 0 := (ending_includes reached.typed.2.2.2.2.1 source.returned source.closing).1
  have result := ControlNative.Application.body_workers (p := m) (stop := stop) (required := required)
    physical (fun _ => rfl) entry (equal ▸ positive)
  change Predicate.Native.ValidFlow (m.native sc) (ControlNative.Application.body m sc (input h s) stop required).scan.facts ∧
    ControlNative.SourceTree.CheckedFrom (ControlNative.Application.sourceStep m) (ControlNative.Application.WorkerSite physical.toPhysicalWorkers m)
      (.range sc (input h s) (ControlNative.Application.body m sc (input h s) stop required).scan.position) at result
  rw [← equal] at result
  have finalFlow : Predicate.Native.ValidFlow root term.scan.facts := ctx ▸ result.1
  have returned := packageReturnRead (h := h) (s := s) (out := term)
    (installed.bodyReaders root.scalarNames term.scan.facts installed.contextValid finalFlow)
    source.source.original.started source.source.original.bounded
  refine ⟨finalFlow, result.2 _ source.source.original.anchored, fun _ => returned, ?_⟩
  intro v value
  have terminal := source.source.returned
  rw [value] at terminal
  cases terminal with
  | function _ chosen =>
    exact packageReturnValue (h := h) (s := s) (out := term) (static := static)
      returned same chosen.original.returned

end Silver.ScalarFunctions.Initializers.MainPhysical.Application
