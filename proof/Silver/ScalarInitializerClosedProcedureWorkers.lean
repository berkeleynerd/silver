module

public import Silver.ScalarClosedRoutineNativeFrame
public import Silver.ScalarInitializerClosedOutputWorkers
public import Silver.ScalarInitializerClosedLocalWorkers

@[expose] public section

namespace Silver.ScalarFunctions.Initializers.ClosedPhysical
open Predicate Compose Occurrence Occurrence.Mixed ExpressionFunctions MainPhysical ConditionNative ConditionNative.Reached ApplicationPackages

structure ProcedureWorkers (w : PhysicalWorkers) {d outer arguments prior earlier header lengths after}
    (source : Ordinary.ProcedureAt d outer arguments prior earlier header lengths after) : Prop where
  objects : Single.ClosedLocalCalls w (readStoredObjects_source source.declarations)
  outputs : ∀ row ∈ d.outputs, OutputWorker w d.file d.inputStart d.locals.control.scalarNames.length
    (ProcedureBodyNative.closedCatalog header) row
  statements : WorkerTrace w d.file d.context (ProcedureBodyNative.closedCatalog header) header.procedures
    ((Ordinary.closedPrefix prior).bodies emptyFrame) d.start .endOnly (!decide (d.ready.position > d.inputStart.position)) d.statements

theorem procedureWorkers {d outer arguments prior earlier lengths after} (physical : PhysicalLibrary)
    (source : Ordinary.ProcedureAt d outer arguments prior earlier (procedureHeaderFrame d.file.prefixBytes outer arguments) lengths after)
    (observed : Ordinary.ProcedureObservations (procedureCalls d.file) d.file.prefixBytes outer arguments d.locals.control d.bound d.ready after)
    (legal : Expressions.ValidText d.file.prefixBytes) {schema : Packages.StateSchema} (safe : prior.Valid schema)
    (matched : prior.Matches outer)
    (accepted : (ProcedureBodyNative.declaration (procedureCalls d.file) d.file.prefixBytes outer arguments).position ≠ 0) :
    ProcedureWorkers physical.toPhysicalWorkers source := by
  let h := procedureHeaderFrame d.file.prefixBytes outer arguments
  let cat := ProcedureBodyNative.closedCatalog h
  let static := (Ordinary.closedPrefix prior).bodies emptyFrame
  let count := d.locals.control.scalarNames.length
  let cin := procedurePrefixContext d.inputStart count
  let assigned := Ordinary.procedureInitialized d.file.prefixBytes d.bound d.ready
  have header := (ProcedureBodyNative.declaration_header source.outerValid accepted).1
  have fields := (source.headerRead.bodyRanges (readStoredObjects_source source.declarations)).fields
  have types : d.inputStart.arrayNames.types = h.arrayNames.types := by
    have boundTypes := congrArg (fun q : ParserState => q.arrayNames.types) source.parameters.fields
    have localTypes := congrArg (fun q : ParserState => q.arrayNames.types) fields
    exact boundTypes.trans localTypes
  have same : SameDeclarations (CatalogDeclarations.lookup cat cin.arrayTypes) static := by
    change SameDeclarations (CatalogDeclarations.lookup cat d.inputStart.arrayNames.types) static
    rw [types, show static = prior.closed from Ordinary.closedPrefix_bodies ..]
    exact closedMatched h true prior (procedureHeader_matches matched header)
  have bodyTypes : d.ready.arrayNames.types = d.inputStart.arrayNames.types := by
    have kept := congrArg (fun q : ParserState => q.arrayNames.types) source.outputs.fields
    exact kept
  have bodyMatched : SameDeclarations (CatalogDeclarations.lookup cat d.ready.arrayNames.types) static := bodyTypes ▸ same
  have formals := RoutineCatalogNative.procedure_formals_typed legal header.valid
  have body := procedureBody (file := d.file) observed rfl rfl
  have done := workerBodyScan source.statementFrame physical source.fileValid legal (cat := cat) rfl rfl
    header.valid.functions header.valid.2.2.2.2.2.2.2.1 formals header.valid.procedures bodyMatched assigned true body
    (observed.successfulEnding accepted).2.2.2.1 source.anchored
  refine ⟨Single.closedLocalWorkers physical source.fileValid legal source.headerRead source.outerValid source.headerValid source.first
    safe source.declarations, ?_, done.1⟩
  have sizes : ∀ name ∈ (nativeContext cin).names, name.staticLength ≤ maxSourceLength := by
    change ∀ name ∈ d.inputStart.names, _
    rw [source.inputStatementFrame.names]
    intro _ absent
    cases absent
  have family := Single.emptyBodyWorkerFamily physical (file := d.file) (nativeContext cin) cat rfl source.fileValid legal rfl sizes
    header.valid.functions header.valid.2.2.2.2.2.2.2.1 formals same
  have workers := family cin.scalarNames (procedurePrefixFacts d.inputStart count)
    (source.inputStatementFrame.native false).1 source.inputStatementFrame.prefixFlow
  have closed : cin.hasArguments = false := by
    change decide (d.inputStart.dynamicFirst ≠ 0) = false
    simp [source.inputStatementFrame.noArgument]
  exact outputWorkers source.outputs closed source.canonicalLengths workers source.inputFirst source.inputValid.1

end Silver.ScalarFunctions.Initializers.ClosedPhysical
