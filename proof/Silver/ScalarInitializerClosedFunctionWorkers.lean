module

public import Silver.ScalarClosedRoutineNativeFrame
public import Silver.ScalarInitializerClosedBodyWorkers
public import Silver.ScalarInitializerClosedLocalWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainPhysical ConditionNative ConditionNative.Reached ApplicationPackages

def ReturnWorker (w : PhysicalWorkers) (d : Ordinary.LocalFunction) (cat : Visibility.Catalog) (after : BodyScan) : Prop :=
  let c := nativeContext d.context
  let args : Workers.Inputs := ⟨d.file.prefixBytes, c, ArrayBindings.InitializerCells.ofList [], cat, NativeInput.ordinary⟩
  let pos := fixedAfter d.file.prefixBytes after.position "return" true
  NativeInput.implementation.eval (w.inputCalls d.file args after.facts) (RoutineReturn.formal d.resultType) pos =
    NativeInput.parsedResult ⟨d.context, cat, none⟩ d.tail.returned

structure FunctionWorkers (w : PhysicalWorkers) {d outer arguments prior header lengths after}
    (source : Ordinary.LocalAt d outer arguments prior header lengths after) : Prop where
  objects : Single.ClosedLocalCalls w (readStoredObjects_source source.declarations)
  statements : WorkerTrace w d.file d.context (localCatalog header) {} ((Ordinary.closedPrefix prior).bodies emptyFrame)
    d.start .returnOnly false d.tail.statements
  returned : ReturnWorker w d (localCatalog header) after.scan

attribute [local irreducible] NativeInput.callsAt reachedSource initializerLengths

theorem functionWorkers {d outer arguments prior lengths after} (physical : PhysicalLibrary)
    (source : Ordinary.LocalAt d outer arguments prior (functionHeaderFrame d.file.prefixBytes outer arguments) lengths after)
    (observed : Ordinary.FunctionObservations d (functionCalls d.file) outer arguments after)
    (legal : Expressions.ValidText d.file.prefixBytes) {schema : Packages.StateSchema} (safe : prior.Valid schema)
    (matched : prior.Matches outer)
    (accepted : (FunctionBodyNative.declaration (functionCalls d.file) d.file.prefixBytes outer arguments).position ≠ 0) :
    FunctionWorkers physical.toPhysicalWorkers source := by
  let h := functionHeaderFrame d.file.prefixBytes outer arguments
  let cat := localCatalog h
  let static := (Ordinary.closedPrefix prior).bodies emptyFrame
  let frame := Ordinary.procedureStart d.file.prefixBytes d.bound
  have header := (FunctionBodyNative.declaration_header source.outerValid accepted).1
  have fields := (source.headerRead.bodyRanges (readStoredObjects_source source.declarations)).fields
  have types : d.context.arrayTypes = h.arrayNames.types := by
    have boundTypes := congrArg (fun q : ParserState => q.arrayNames.types) source.parameters.fields
    have localTypes := congrArg (fun q : ParserState => q.arrayNames.types) fields
    exact boundTypes.trans localTypes
  have same : SameDeclarations (CatalogDeclarations.lookup cat d.context.arrayTypes) static := by
    rw [types, show static = prior.closed from Ordinary.closedPrefix_bodies ..]
    exact closedMatched h false prior (functionHeader_matches matched header)
  have seen := workerBody (state := frame) source.statementFrame physical source.fileValid legal (cat := cat) rfl rfl
    header.valid.functions header.valid.2.2.2.2.2.2.2.1 (RoutineCatalogNative.function_formals_typed legal header.valid)
    (ProcedureBindings.valid_empty _) same false
    observed.body (Nat.ne_of_gt (Nat.lt_of_lt_of_le (OriginalFile.first_pos source.fileValid) source.body.start)) source.anchored
  refine ⟨Single.closedLocalWorkers physical source.fileValid legal source.headerRead source.outerValid source.headerValid
    source.first safe source.declarations, seen.1, ?_⟩
  let pos := fixedAfter d.file.prefixBytes after.scan.position "return" true
  have sourceRead := source.body.returned
  dsimp only [RoutineReturn.read] at sourceRead
  split at sourceRead
  next missing => contradiction
  next positive =>
    have window := ApplicationPackageObjectRows.fixed_window (by decide : 0 < "return".toList.length) positive
    have readers := (seen.2 NativeInput.ordinary (Or.inl ⟨rfl, rfl⟩) True.intro pos
      (Nat.le_trans source.body.start (Nat.le_of_lt window.1)) window.2).2.2.2 (RoutineReturn.formal d.resultType)
    have closed : d.context.hasArguments = false := by
      change decide (d.bound.dynamicFirst ≠ 0) = false
      have noArg : d.bound.dynamicFirst = 0 := source.statementFrame.noArgument
      simp [noArg]
    change NativeInput.implementation.eval _ (RoutineReturn.formal d.resultType) pos =
      NativeInput.implementation.eval
        (NativeInput.callsAt d.file (nativeContext d.context).model cat NativeInput.ordinary after.scan.facts (nativeContext d.context).model.flow
          static (initializerLengths d.file.prefixBytes (nativeContext d.context).model)) _ pos at readers
    rw [nativeContext_model _ closed, ← source.canonicalLengths, NativeInput.reached_projection window.2, sourceRead] at readers
    exact readers

end Silver.ScalarFunctions.Initializers.ClosedPhysical
